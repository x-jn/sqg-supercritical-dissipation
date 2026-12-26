/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Static
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-time traces of periodic SQG solutions

A fixed output frequency costs only its own radius, so the mass estimate
suffices for a uniform Lipschitz bound on that coefficient. The endpoint
trace below is a sequence of Fourier coefficients. No rapid decay or
classical equation is assumed there.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Filter Set
open scoped Topology

variable {a b : Field} {f : History} {β ν S T R t : ℝ}

namespace Rayleigh

theorem coupling_output (p q : Mode) : |coupling p q| ≤ radius (p+q) := by
  have h : coupling p q = coupling p (p+q) := by
    unfold coupling
    congr 1
    simp only [wedge, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  rw [h]
  exact abs_coupling_le _ _

theorem adv_mass_bound (ha : Rapid a) (k : Mode) :
    ‖adv a a k‖ ≤ radius k * mass a := by
  let e : Mode ≃ Mode := (show Function.Involutive (fun p : Mode => k-p) from
    fun p => sub_sub_cancel k p).toPerm _
  have hs := mass_sum ha
  have h' : HasSum (fun p => ‖a (k-p)‖^2) (mass a) := e.hasSum_iff.mpr hs
  refine (norm_tsum_le_tsum_norm (ha.summable_interaction ha k).norm).trans ?_
  conv_rhs => rw [show radius k * mass a = (radius k / 2) * (mass a + mass a) by ring]
  refine hasSum_le ?_ (ha.summable_interaction ha k).norm.hasSum
    ((hs.add h').mul_left (radius k / 2))
  intro p
  rw [interaction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbound : |coupling p (k-p)| ≤ radius k := by
    simpa only [add_sub_cancel] using coupling_output p (k-p)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound
    (norm_nonneg _)) (norm_nonneg _)).trans ?_
  linarith only [mul_nonneg (radius_nonneg k) (sq_nonneg (‖a p‖ - ‖a (k-p)‖))]

theorem mass_nonneg (a : Field) : 0 ≤ mass a :=
  tsum_nonneg (fun _ => mul_nonneg zero_le_one (sq_nonneg _))

/-- An explicit bound uniform in the higher norms of the solution. -/
def traceSpeed (β ν M : ℝ) (k : Mode) : ℝ :=
  radius k * M + |decayRate β ν k| * (1 + M)

theorem rhs_le_speed (ha : Rapid a) {M : ℝ} (hM : mass a ≤ M) (β ν : ℝ) (k : Mode) :
    ‖rhs β ν a k‖ ≤ traceSpeed β ν M k := by
  have hk : ‖a k‖^2 ≤ M := ((mass_sum ha).summable.le_tsum k
    (fun _ _ => sq_nonneg _)).trans (by simpa only [mass, energy, one_mul] using hM)
  unfold rhs traceSpeed
  refine (norm_sub_le _ _).trans (add_le_add ((adv_mass_bound ha k).trans
    (mul_le_mul_of_nonneg_left hM (radius_nonneg k))) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [hk, sq_nonneg (‖a k‖ - 1/2)]

/-- Every bounded frequency disk meets the integer lattice in a finite set. -/
theorem modes_below (R : ℝ) : ∃ P : Finset Mode, ∀ k, radius k < R → k ∈ P := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let J := Finset.Icc (-(n:ℤ)) (n:ℤ)
  refine ⟨J ×ˢ J, ?_⟩
  intro k hk
  have h : radius k ≤ (n : ℝ) := (hk.trans hn).le
  have h1 : |k.1| ≤ (n : ℤ) := by exact_mod_cast (abs_fst_le_radius k).trans h
  have h2 : |k.2| ≤ (n : ℤ) := by exact_mod_cast (abs_snd_le_radius k).trans h
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h1),
    Finset.mem_Icc.mpr (abs_le.mp h2)⟩

theorem lowMass_tendsto (h : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) (R : ℝ) :
    Tendsto (fun t => lowMass R (f t)) (𝓝[<] T) (𝓝 (lowMass R b)) := by
  obtain ⟨P,hP⟩ := modes_below R
  have he (c : Field) : lowMass R c = ∑ k ∈ P, if radius k < R then ‖c k‖^2 else 0 := by
    refine tsum_eq_sum (fun k hk => ite_eq_right (fun hr => hk (hP _ hr)))
  simp only [he]
  refine tendsto_finsetSum _ (fun k _ => ?_)
  by_cases hk : radius k < R
  · simp only [ite_eq_left hk]
    exact (h k).norm.pow 2
  simp only [ite_eq_right hk]
  exact tendsto_const_nhds

/-- A closed-time solution estimate valid uniformly before the endpoint
requires no equation at T itself. -/
theorem mode_tendsto (hT : 0 < T) (hs : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (k : Mode) :
    ∃ z : ℂ, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 z) := by
  have hspeed : 0 ≤ traceSpeed β ν (mass a) k :=
    add_nonneg (mul_nonneg (radius_nonneg k) (mass_nonneg a)) (mul_nonneg (abs_nonneg _)
      (add_nonneg zero_le_one (mass_nonneg a)))
  have hLip : LipschitzOnWith ⟨traceSpeed β ν (mass a) k, hspeed⟩
      (fun t => f t k) (Ioo 0 T) := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun u => rhs β ν (f u) k) ?_ ?_
    · intro t ht
      obtain ⟨S,hS,hST⟩ := exists_between ht.2
      have hd := (hs S (ht.1.trans hS) hST).mode_deriv t ⟨ht.1.le,hS.le⟩ k
      exact (hd.hasDerivAt (Icc_mem_nhds ht.1 hS)).hasDerivWithinAt
    · intro t ht
      have hf := hs t ht.1 ht.2
      have ht' := right_mem_Icc.mpr ht.1.le
      change ‖rhs β ν (f t) k‖ ≤ traceSpeed β ν (mass a) k
      exact rhs_le_speed (hf.rapid.atTime ht') (hf.mass_le hb hu hn ht') β ν k
  exact cauchy_map_iff_exists_tendsto.mp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    hLip.uniformContinuousOn (le_principal_iff.mpr (Ioo_mem_nhdsLT hT)))

/-- A bounded sequence of masses passes a square-summable trace to the endpoint
by testing arbitrary finite sums. -/
theorem trace_mass (hT : 0 < T) (hM : ∀ t ∈ Ioo 0 T, mass (f t) ≤ mass a)
    (hr : ∀ t ∈ Ioo 0 T, Rapid (f t))
    (h : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) :
    Summable (fun k => ‖b k‖^2) ∧ mass b ≤ mass a := by
  have hP (P : Finset Mode) : ∑ k ∈ P, ‖b k‖^2 ≤ mass a := by
    have hlim : Tendsto (fun u => ∑ k ∈ P, ‖f u k‖^2) (𝓝[<] T) (𝓝 (∑ k ∈ P, ‖b k‖^2)) :=
      tendsto_finsetSum _ (fun k _ => (h k).norm.pow 2)
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    refine (Summable.sum_le_tsum P (fun _ _ => sq_nonneg _) (mass_sum (hr t ht)).summable).trans ?_
    simpa only [mass, energy, one_mul] using hM t ht
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hP
  exact ⟨hs, by simpa only [mass, energy, one_mul] using hs.tsum_le_of_sum_le hP⟩

theorem trace_reality (hT : 0 < T) (hr : ∀ t ∈ Ioo 0 T, RealMeanZero (f t))
    (h : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) : RealMeanZero b := by
  constructor
  · apply tendsto_nhds_unique (h 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using (hr t ht).1.symm
  · intro k
    apply tendsto_nhds_unique (h (-k))
    apply (h k).star.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using ((hr t ht).2 k).symm

end Rayleigh

end DSQG
