/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Forcing
public import Sqg.Rayleigh.Interpolation
public import Sqg.Rayleigh.NoContact
public import Sqg.Local

/-!
# Smooth terminal traces force growth faster than any fixed power

A singular solution cannot have simultaneously a rapidly decreasing
coefficientwise terminal trace and a polynomial upper bound for the sixth
Sobolev energy. The proof compares to a finite polynomial with prescribed
residual order. It constructs no solution of a backwards parabolic equation.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f g e : History} {β ν T : ℝ}

namespace Rayleigh

private theorem close_limit (hg : FiniteMaximal β ν a g T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hf : Jet T f) (htrace : ∀ k, Tendsto (fun s => g s k) (𝓝[<] T) (𝓝 (f T k))) :
    Tendsto (fun t => ham (g t - f t)) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨B,_,hB⟩ := mass_bound hf.uniform
  obtain ⟨d,_,hd⟩ := hf.derivative
  refine ham_tendsto_zero (f:=fun t => g t - f t) (M:=2 * (mass a + B)) hg.1 ?_ ?_ ?_
  · intro t ht
    have h := hg.2.1 t ht.1 ht.2
    have ht' := right_mem_Icc.mpr ht.1.le
    refine (mass_sub (mass_sum (h.rapid.atTime ht')).summable
      (mass_sum (hf.datum t).2).summable).2.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (h.mass_le hb hu hn ht')
      (hB t (Ioo_subset_Icc_self ht))) (by norm_num)
  · intro t ht
    exact (mass_sum (datum_sub ((hg.2.1 t ht.1 ht.2).datum_at
      (right_mem_Icc.mpr ht.1.le)) (hf.datum t)).2).summable
  · intro k
    have hlim := (hd T k).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio T))
    simpa only [Pi.sub_apply, sub_self] using (htrace k).sub hlim

/-- A residual of order n enforces contact to at least that order along a
sequence of times, even for a singular solution with only a Fourier trace. -/
theorem close_predictor (hg : FiniteMaximal β ν a g T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hf : Jet T f) (he : Jet T e) (n : ℕ)
    (hD : ∀ t k, HasDerivAt (fun s => f s k) (rhs β ν (f t) k + (T-t)^n • e t k) t)
    (htrace : ∀ k, Tendsto (fun s => g s k) (𝓝[<] T) (𝓝 (f T k))) :
    ∃ᶠ t in 𝓝[<] T, ham (g t - f t) < ((T-t)^n)^2 := by
  obtain ⟨A,hA,hbound⟩ := hf.uniform.firstMom_bound
  obtain ⟨B,hB,hres⟩ := mass_bound he.uniform
  let F := fun t => (T-t)^n • e t
  have hF : Jet T F := he.power n
  intro hbad
  refine no_contact (D:=fun t => g t - f t)
    (M':=fun t => perturbedMass β ν (f t) (g t) (F t))
    (H':=fun t => perturbedHam β ν (f t) (g t) (F t))
    hb hu hn (show 0 < A+1+B by positivity) (close_limit hg hb hu hn hf htrace) ?_
  filter_upwards [Ioo_mem_nhdsLT hg.1, hbad] with t ht h
  have h' : ((T-t)^n)^2 ≤ ham (g t - f t) := le_of_not_gt h
  have hcost : mass (F t) ≤ B * ham (g t - f t) := by
    rw [show F t = (T-t)^n • e t from rfl, mass_smul, mul_comm]
    exact mul_le_mul (hres t (Ioo_subset_Icc_self ht)) h' (sq_nonneg _) hB
  obtain ⟨S,hS,hT⟩ := exists_between ht.2
  have hsol := hg.2.1 S (ht.1.trans hS) hT
  have hgt := hsol.datum_at (show t ∈ Icc 0 S from ⟨ht.1.le,hS.le⟩)
  have hder := perturbed_deriv hsol hb hu hf hF hD hT.le (show t ∈ Ioo 0 S from ⟨ht.1,hS⟩)
  exact ⟨datum_sub hgt (hf.datum t),
    (sq_pos_of_pos (pow_pos (sub_pos.mpr ht.2) n)).trans_le h', hder.1, hder.2,
    perturbed_bounds (hf.datum t) hgt (hF.datum t).2 hB (hbound t (Ioo_subset_Icc_self ht))
      hcost⟩

end Rayleigh

/-- All polynomial bounds on the squared order-six Sobolev norm fail if a
smooth solution blows up in finite time with rapidly decaying Fourier trace. -/
theorem FiniteMaximal.smooth_trace_growth (hg : FiniteMaximal β ν a g T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hdata : Datum b)
    (htrace : ∀ k, Tendsto (fun s => g s k) (𝓝[<] T) (𝓝 (b k))) (P : ℕ) (K : ℝ) :
    ∃ᶠ t in 𝓝[<] T, K < (T-t)^P * sob 6 (g t) := by
  obtain ⟨f,e,hf,he,hT,hD⟩ := exists_predictor T hb hu ν hdata (P*6)
  obtain ⟨B,_,hB⟩ := sob_bound hf.uniform 5
  have h := close_predictor hg hb hu hn hf he (P*6) hD (by rw [hT]; exact htrace)
  have hlarge := (hg.blowup hb hu hn).eventually (eventually_gt_atTop (K+2*B+2))
  intro hbad
  apply h
  filter_upwards [Ioo_mem_nhdsLT hg.1, Ioo_mem_nhdsLT (show T-1 < T by linarith),
    hlarge, hbad] with t ht hs hlarge' hbad'
  intro hsmall
  have hgt := (hg.2.1 t ht.1 ht.2).datum_at (right_mem_Icc.mpr ht.1.le)
  have hx := sub_pos.mpr ht.2
  have hx' : T-t ≤ 1 := by linarith only [hs.1]
  rw [pow_mul] at hsmall
  have h₁ := interp_small hgt (hf.datum t) (pow_pos hx P) (pow_le_one₀ hx.le hx') hsmall.le
  exact (not_lt_of_ge (h₁.trans (add_le_add_left
    (add_le_add (le_of_not_gt hbad') (mul_le_mul_of_nonneg_left (hB t (Ioo_subset_Icc_self ht))
      (by norm_num : (0:ℝ) ≤ 2))) 2))) hlarge'

/-- A singularity with any polynomial upper bound at order six must have a
terminal trace that fails rapid decrease. -/
theorem FiniteMaximal.trace_not_rapid (hg : FiniteMaximal β ν a g T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun s => g s k) (𝓝[<] T) (𝓝 (b k)))
    (P : ℕ) (K : ℝ) (hpoly : ∀ᶠ t in 𝓝[<] T, (T-t)^P * sob 6 (g t) ≤ K) :
    ¬ Rapid b := by
  intro hr
  have hreal : RealMeanZero b := trace_reality hg.1
    (fun t ht => (hg.2.1 t ht.1 ht.2).reality t (right_mem_Icc.mpr ht.1.le)) htrace
  exact (hg.smooth_trace_growth hb hu hn ⟨hreal,hr⟩ htrace P K)
    (hpoly.mono (fun _ ht => not_lt_of_ge ht))

end DSQG
