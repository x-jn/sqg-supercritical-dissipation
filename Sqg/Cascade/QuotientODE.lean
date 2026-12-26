/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.ODE

/-!
# Comparison principle for two truncated dissipative moments

The comparison starts at a radius at least N. This is essential for the
spectral comparison after flooring the radius in the denominator at N.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Set Rayleigh

variable {β ν S N A C : ℝ}

private theorem decreasing {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 S))
    (hd : ∀ u ∈ Ioo 0 S, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d u) :
    AntitoneOn g (Icc 0 S) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
  · rw [interior_Icc]
    intro u hu
    obtain ⟨_,_,h⟩ := hd u hu
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu
    obtain ⟨d,hd',h⟩ := hd u hu
    rw [h.deriv]
    exact hd'

/-- No division by a time-dependent norm or lower bound on that norm
is used. The dissipative exponent is integrated exactly in the first step. -/
theorem compare {Y Z D G M' H' : ℝ → ℝ}
    (hb : 0 < β) (hn : 0 < ν) (hA : 0 < A) (hC : 0 < C) (hcN : N ≤ C)
    (mc : ContinuousOn Y (Icc 0 S)) (hc : ContinuousOn Z (Icc 0 S))
    (md : ∀ u ∈ Ioo 0 S, HasDerivAt Y (M' u) u)
    (hd : ∀ u ∈ Ioo 0 S, HasDerivAt Z (H' u) u)
    (mb : ∀ u ∈ Ioo 0 S, M' u ≤ A * Y u - 2 * ν * D u)
    (hh : ∀ u ∈ Ioo 0 S, -A * Z u - 2 * ν * G u ≤ H' u)
    (hz : ∀ u ∈ Ioo 0 S, 0 ≤ Z u)
    (hdis : ∀ u ∈ Ioo 0 S, ∀ r : ℝ, N ≤ r →
      r ^ β * (Y u - r * Z u) ≤ D u - r * G u)
    (hloss : ∀ u ∈ Ioo 0 S, ∀ r : ℝ, 0 < r → Y u ≤ r * Z u → G u ≤ r ^ β * Z u)
    (hi : Y 0 ≤ C * Z 0) :
    ∀ u ∈ Icc 0 S, Y u ≤ C * Real.exp (2*A*u) * Z u ∧
      Z 0 ≤ Real.exp ((A + 2 * ν * (C * Real.exp (2*A*S)) ^ β) * u) * Z u := by
  let B := 2*A/3
  have hB : 0 < B := by unfold B; positivity
  have hBA : 3*B = 2*A := by unfold B; ring
  let R := moving B C
  let I := accum β ν B C
  have hRc : ContinuousOn R (Icc 0 S) :=
    fun t _ => (moving_deriv B C t).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Icc 0 S) :=
    fun t _ => (accum_deriv ν t hb hB hC).continuousAt.continuousWithinAt
  let P := fun u => Real.exp (I u - A*u) * (Y u - R u * Z u)
  have hP : AntitoneOn P (Icc 0 S) := by
    refine decreasing ((hIc.sub (continuousOn_const.mul continuousOn_id)).rexp.mul
      (mc.sub (hRc.mul hc))) ?_
    intro u hu'
    have hI : HasDerivAt I (2 * ν * R u ^ β) u := accum_deriv ν u hb hB hC
    have hR : HasDerivAt R (2 * A * R u) u := by
      rw [← hBA]
      exact moving_deriv B C u
    have hlin : HasDerivAt (fun v => A*v) A u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul A
    refine ⟨_, ?_, (hI.sub hlin).exp.mul ((md _ hu').sub (hR.mul (hd _ hu')))⟩
    simp only [Pi.sub_apply]
    have hr : 0 < R u := moving_pos B u hC
    have hNR : N ≤ R u := hcN.trans (le_mul_of_one_le_right hC.le
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity : 0 ≤ 3*B) hu'.1.le)))
    have he := Real.exp_pos (I u - A*u)
    have hv := mul_le_mul_of_nonneg_left (hdis u hu' (R u) hNR)
      (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hn) he).le
    have hm := mul_le_mul_of_nonneg_left (mb u hu') he.le
    have hH := mul_le_mul_of_nonneg_left (hh u hu') (mul_pos he hr).le
    linarith only [hv, hm, hH]
  have hm : ∀ u ∈ Icc 0 S, Y u ≤ R u * Z u := by
    intro u hu'
    have hzero : P 0 ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      simpa only [R, moving_zero, sub_nonpos] using hi
    have h := (hP (left_mem_Icc.mpr (hu'.1.trans hu'.2)) hu' hu'.1).trans hzero
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))
  let L := A + 2 * ν * R S ^ β
  let Q := fun u => -(Real.exp (L * u) * Z u)
  have hQ : AntitoneOn Q (Icc 0 S) := by
    refine decreasing (((continuousOn_const.mul continuousOn_id).rexp.mul hc).neg) ?_
    intro u hu'
    have hlin : HasDerivAt (fun v => L*v) L u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul L
    refine ⟨_, ?_, (hlin.exp.mul (hd _ hu')).neg⟩
    have he := Real.exp_pos (L*u)
    have hr : R u ≤ R S :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hu'.2.le (by positivity : 0 ≤ 3*B))) hC.le
    have hdis' := hloss u hu' (R S) (moving_pos B S hC)
      ((hm u (Ioo_subset_Icc_self hu')).trans (mul_le_mul_of_nonneg_right hr (hz u hu')))
    have hv := mul_le_mul_of_nonneg_left hdis' (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hn) he).le
    have hH := mul_le_mul_of_nonneg_left (hh u hu') he.le
    dsimp only [L] at hv hH ⊢
    linarith only [hv, hH]
  intro u hu'
  have h := hQ (left_mem_Icc.mpr (hu'.1.trans hu'.2)) hu' hu'.1
  simpa only [Q, L, R, moving, hBA, mul_zero, Real.exp_zero, one_mul, neg_le_neg_iff] using
    And.intro (hm u hu') h

end DSQG.Cascade.Quotient
