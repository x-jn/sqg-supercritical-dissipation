/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Base
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Positivity of the multiplier for compressive sheets

Two product identities remove the complex denominators. The triple-angle
identity for sinh then gives a uniform polynomial minorant of the numerator.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

private def angle (x : ℝ) : ℂ := ((shift x + 1) * Real.pi) / 2

private theorem angle_sum (x : ℝ) :
    angle x + angle (-x) = (Real.pi : ℂ) / 2 + Real.pi := by
  simp only [angle, shift, Complex.ofReal_neg]
  ring

private theorem angle_diff (x : ℝ) :
    angle x - angle (-x) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
  simp only [angle, shift, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private theorem cos_pair (x : ℝ) :
    Complex.cos (angle x) * (2 * Complex.cos (angle (-x))) = Real.cosh (Real.pi * x) := by
  calc
    _ = Complex.cos (angle x + angle (-x)) + Complex.cos (angle x - angle (-x)) := by
      rw [Complex.cos_add, Complex.cos_sub]
      ring
    _ = _ := by
      rw [angle_sum, angle_diff, Complex.cos_add_pi, Complex.cos_pi_div_two, Complex.cos_mul_I,
        Complex.ofReal_cosh, neg_zero, zero_add]

/-- The angular boundary value problem is nonsingular on the chosen line. -/
theorem sector_cos_ne (x : ℝ) : Complex.cos (((shift x + 1) * Real.pi) / 2) ≠ 0 := by
  have h : (Real.cosh (Real.pi * x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cosh_pos _).ne'
  rw [← cos_pair] at h
  exact left_ne_zero_of_mul h

theorem sector_tan_mul_cosh (x : ℝ) :
    Complex.tan (((shift x + 1) * Real.pi) / 2) * Real.cosh (Real.pi * x) =
      -1 + (Real.sinh (Real.pi * x) : ℂ) * Complex.I := by
  have hc : Complex.cos (angle x) ≠ 0 := sector_cos_ne x
  change Complex.tan (angle x) * _ = _
  rw [Complex.tan_eq_sin_div_cos, ← cos_pair, ← mul_assoc, div_mul_cancel₀ _ hc]
  calc
    _ = Complex.sin (angle x + angle (-x)) + Complex.sin (angle x - angle (-x)) := by
      rw [Complex.sin_add, Complex.sin_sub]
      ring
    _ = _ := by
      rw [angle_sum, angle_diff, Complex.sin_add_pi, Complex.sin_pi_div_two,
        Complex.sin_mul_I, Complex.ofReal_sinh]

private theorem shift_product (x : ℝ) :
    ((9 / 4 + x^2 : ℝ) : ℂ) = (shift x + 1) * (3/2 - x * Complex.I) := by
  unfold shift
  push_cast
  linear_combination (x : ℂ)^2 * Complex.I_sq

private theorem rational_numerator (x y : ℝ) :
    (-(shift x)^3 * (3/2 - x * Complex.I) * (-1 + y * Complex.I)).re =
      x*y - x^4 - 3/2*x^2 + 3/16 := by
  norm_num [shift, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- The sign multiplier has no real poles. This identity leaves both
strictly positive denominators on the left. -/
theorem signSymbol_identity (x : ℝ) :
    signSymbol x * (9 / 4 + x^2) * Real.cosh (Real.pi * x) =
      x * Real.sinh (Real.pi*x) - x^4 - 3/2*x^2 + 3/16 := by
  have hn : shift x + 1 ≠ 0 := by
    have hp : ((9 / 4 + x^2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (9 / 4 + x^2 : ℝ) ≠ 0 by positivity)
    rw [shift_product] at hp
    exact left_ne_zero_of_mul hp
  rw [signSymbol, ← Complex.re_mul_ofReal, ← Complex.re_mul_ofReal, shift_product, factor,
    ← mul_assoc _ (shift x + 1), mul_assoc _ _ (shift x + 1), div_mul_cancel₀ _ hn,
    mul_right_comm (-(shift x)^3) _ (3/2 - x * Complex.I), mul_assoc _ _ (Real.cosh _ : ℂ),
    sector_tan_mul_cosh, rational_numerator]

private theorem sinh_minorant (x : ℝ) :
    4 * x^4 + 3 * x^2 ≤ x * Real.sinh (Real.pi*x) := by
  have aux (y : ℝ) (hy : 0 ≤ y) : 4*y^3 + 3*y ≤ Real.sinh (Real.pi*y) := by
    refine le_trans ?_ (Real.sinh_le_sinh.mpr
      (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hy))
    rw [Real.sinh_three_mul]
    have h := Real.self_le_sinh_iff.mpr hy
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 3) (by norm_num))
      (mul_le_mul_of_nonneg_left h (by norm_num))
  rcases le_total 0 x with hx | hx
  · convert mul_le_mul_of_nonneg_left (aux x hx) hx using 1
    ring
  · have hy := neg_nonneg.mpr hx
    have h := mul_le_mul_of_nonneg_left (aux (-x) hy) hy
    rw [mul_neg Real.pi x, Real.sinh_neg, neg_mul_neg] at h
    convert h using 1
    ring

/-- Strict positivity, including at zero frequency. -/
theorem signSymbol_pos (x : ℝ) : 0 < signSymbol x := by
  have h : 0 < signSymbol x * (9 / 4 + x^2) * Real.cosh (Real.pi * x) := by
    rw [signSymbol_identity]
    nlinarith [sinh_minorant x, sq_nonneg x, sq_nonneg (x^2)]
  exact pos_of_mul_pos_left (pos_of_mul_pos_left h (Real.cosh_pos _).le) (by positivity)

end DSQG.Fisher

