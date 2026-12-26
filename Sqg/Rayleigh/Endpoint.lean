/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Dynamic
public import Sqg.Rayleigh.Trace

/-!
# A quantitative low-frequency trace at a hypothetical first singularity

All statements here concern a left limit. No endpoint solution or
extension through the endpoint is built into the assumptions.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter
open scoped Topology

variable {a b : Field} {f : History} {β ν T : ℝ}

namespace Rayleigh

theorem ham_sum_l2 (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => (radius k)⁻¹ * ‖a k‖^2) (ham a) :=
  (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _))
    (fun k => mul_le_of_le_one_left (sq_nonneg _) (inv_radius_le k)) ha).hasSum

theorem mass_sum_l2 (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => ‖a k‖^2) (mass a) := by
  simpa only [mass, energy, one_mul] using ha.hasSum

theorem ham_split (ha : Summable (fun k => ‖a k‖^2)) {R : ℝ} (hR : 0 < R) :
    ham a ≤ lowMass R a + mass a / R := by
  have hlo : HasSum (fun k => if radius k < R then ‖a k‖^2 else 0) (lowMass R a) := by
    refine (Summable.of_nonneg_of_le ?_ ?_ ha).hasSum
    · intro k
      split <;> positivity
    · intro k
      split
      · exact le_rfl
      exact sq_nonneg _
  rw [div_eq_mul_inv]
  refine hasSum_le ?_ (ham_sum_l2 ha) (hlo.add ((mass_sum_l2 ha).mul_right R⁻¹))
  intro k
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_left (sq_nonneg _) (inv_radius_le k)) (by positivity)
  · rename_i h
    rw [zero_add, mul_comm _ (R⁻¹)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hR (le_of_not_gt h)) (sq_nonneg _)

theorem mass_sub (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    Summable (fun k => ‖(a-b) k‖^2) ∧ mass (a-b) ≤ 2 * (mass a + mass b) := by
  have h (k : Mode) : ‖(a-b) k‖^2 ≤ 2 * (‖a k‖^2 + ‖b k‖^2) := by
    rw [Pi.sub_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    linarith only [sq_nonneg (‖a k‖ - ‖b k‖)]
  have hs := ((mass_sum_l2 ha).add (mass_sum_l2 hb)).mul_left 2
  have hsub := Summable.of_nonneg_of_le (fun k => sq_nonneg _) h hs.summable
  exact ⟨hsub, hasSum_le h (mass_sum_l2 hsub) hs⟩

/-- On a bounded mass ball, coefficientwise convergence to zero implies
strong convergence to zero in the Hamiltonian seminorm. -/
theorem ham_tendsto_zero {M : ℝ} (hT : 0 < T) (hM : ∀ t ∈ Ioo 0 T, mass (f t) ≤ M)
    (hs : ∀ t ∈ Ioo 0 T, Summable (fun k => ‖f t k‖^2))
    (h : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => ham (f t)) (𝓝[<] T) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    exact Eventually.of_forall (fun t => hc.trans_le (tsum_nonneg
      (fun k => mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _))))
  · intro ε hε
    obtain ⟨R,hR⟩ := exists_gt (max 0 (M / (ε/2)))
    have hRp := (le_max_left _ _).trans_lt hR
    have hcost : M / R < ε / 2 := by
      rw [div_lt_iff₀ hRp, mul_comm]
      exact (div_lt_iff₀ (half_pos hε)).mp ((le_max_right _ _).trans_lt hR)
    have hlow : Tendsto (fun t => lowMass R (f t)) (𝓝[<] T) (𝓝 0) := by
      simpa only [show lowMass R (0 : Field) = 0 by simp [lowMass]] using
        lowMass_tendsto (b := 0) h R
    filter_upwards [Ioo_mem_nhdsLT hT, hlow.eventually (gt_mem_nhds (half_pos hε))]
      with t ht hlow'
    refine (ham_split (hs t ht) hRp).trans_lt ?_
    have hhigh := (div_le_div_of_nonneg_right (hM t ht) hRp.le).trans_lt hcost
    change lowMass R (f t) < ε / 2 at hlow'
    linarith only [hlow', hhigh]

theorem zero_solves (β ν : ℝ) (hT : 0 < T) :
    Solves β ν 0 (fun _ => 0) T where
  pos := hT
  initial := rfl
  reality _ _ := by simp [RealMeanZero]
  rapid m := ⟨fun _ => 0, summable_zero, by simp⟩
  equation t _ k := by
    refine ⟨0, ?_, ?_⟩
    · refine (hasSum_zero (β := Mode) (α := ℂ)).congr_fun ?_
      intro p
      simp [interaction]
    · simpa using (hasDerivWithinAt_const t (Icc 0 T) (0 : ℂ))

end Rayleigh

theorem FiniteMaximal.nonzero (hf : FiniteMaximal β ν a f T) : a ≠ 0 := by
  intro hz
  subst a
  exact (lt_irrefl T) (hf.2.2 T _ (Rayleigh.zero_solves β ν hf.1)).1

/-- A putative first singularity carries a nonzero finite-energy Fourier
trace. At least one mode below twice the initial mean radius survives. -/
theorem FiniteMaximal.nonzero_trace (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ b : Field, RealMeanZero b ∧ Summable (fun k => ‖b k‖^2) ∧ mass b ≤ mass a ∧
      (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) ∧
      Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0) ∧
      Real.exp (-(2 * ν * rayleigh a ^ β * T)) * ham a ≤
        2 * lowMass (2 * rayleigh a) b ∧
      ∃ k, radius k < 2 * rayleigh a ∧ b k ≠ 0 := by
  choose b h using Rayleigh.mode_tendsto hf.1 hf.2.1 hb hu hn
  have hM : ∀ t ∈ Ioo 0 T, mass (f t) ≤ mass a :=
    fun t ht => (hf.2.1 t ht.1 ht.2).mass_le hb hu hn (right_mem_Icc.mpr ht.1.le)
  have hr : ∀ t ∈ Ioo 0 T, Datum (f t) :=
    fun t ht => (hf.2.1 t ht.1 ht.2).datum_at (right_mem_Icc.mpr ht.1.le)
  obtain ⟨hl2,hbM⟩ := Rayleigh.trace_mass hf.1 hM (fun t ht => (hr t ht).2) h
  have hret :
      Real.exp (-(2 * ν * rayleigh a ^ β * T)) * ham a ≤ 2 * lowMass (2 * rayleigh a) b := by
    have hlim : Tendsto (fun t => Real.exp (-(2 * ν * rayleigh a ^ β * t)) * ham a)
        (𝓝[<] T) (𝓝 (Real.exp (-(2 * ν * rayleigh a ^ β * T)) * ham a)) :=
      (((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).neg).rexp).mul
        tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlim
      (tendsto_const_nhds.mul (Rayleigh.lowMass_tendsto h (2 * rayleigh a))) ?_
    filter_upwards [Ioo_mem_nhdsLT hf.1] with t ht
    exact (hf.2.1 t ht.1 ht.2).lowMass_lower hb hu hn hf.nonzero (right_mem_Icc.mpr ht.1.le)
  refine ⟨b, Rayleigh.trace_reality hf.1 (fun t ht => (hr t ht).1) h,
    hl2, hbM, h, ?_, hret, ?_⟩
  · have hsub (t) (ht : t ∈ Ioo 0 T) :=
      Rayleigh.mass_sub (Rayleigh.mass_sum (hr t ht).2).summable hl2
    refine Rayleigh.ham_tendsto_zero (f := fun t => f t - b) (M := 2 * (mass a + mass b))
      hf.1 ?_ (fun t ht => (hsub t ht).1) ?_
    · intro t ht
      exact (hsub t ht).2.trans (by linarith only [hM t ht])
    · intro k
      simpa only [Pi.sub_apply, sub_self] using (h k).sub (tendsto_const_nhds (x := b k))
  · obtain ⟨s,hs,hst⟩ := exists_between hf.1
    have hsol := hf.2.1 s hs hst
    have ha := hsol.datum_at (left_mem_Icc.mpr hs.le)
    rw [hsol.initial] at ha
    have hpos := mul_pos (Real.exp_pos (-(2 * ν * rayleigh a ^ β * T)))
      (Rayleigh.ham_pos ha hf.nonzero)
    by_contra! hzero
    have hl : lowMass (2 * rayleigh a) b = 0 := by
      unfold lowMass
      have hz (k : Mode) : (if radius k < 2 * rayleigh a then ‖b k‖^2 else 0) = 0 := by
        split
        · rename_i hk
          simp [hzero k hk]
        rfl
      simp only [hz, tsum_zero]
    rw [hl, mul_zero] at hret
    exact hpos.not_ge hret

end DSQG
