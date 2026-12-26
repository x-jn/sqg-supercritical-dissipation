/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Base
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mixed boundary problem in a sector

The Fourier mode in logarithmic radius satisfies a constant-coefficient ODE
in the angle. A Wronskian with the solution vanishing on the Dirichlet ray
recovers its value on the Neumann ray.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open Set

/-- The endpoint relation holds even at a resonance. -/
theorem sector_identity {s : ℂ} {b : ℝ} {W : ℝ → ℂ} (hb : 0 ≤ b)
    (hw : ∀ φ ∈ Icc 0 b, DifferentiableAt ℝ W φ)
    (hd : ∀ φ ∈ Icc 0 b, HasDerivAt (deriv W) (-s^2 * W φ) φ)
    (hu : W b = 0) :
    deriv W 0 * Complex.sin (s*b) + s * W 0 * Complex.cos (s*b) = 0 := by
  let J : ℝ → ℂ := fun φ =>
    deriv W φ * Complex.sin (s*(b-φ : ℂ)) + s * W φ * Complex.cos (s*(b-φ : ℂ))
  have hJ (φ : ℝ) (hφ : φ ∈ Icc 0 b) : HasDerivAt J 0 φ := by
    have ha : HasDerivAt (fun z : ℂ => s*(b-z)) (-s) (φ : ℂ) := by
      simpa using (((hasDerivAt_id' (φ : ℂ)).const_sub (b : ℂ)).const_mul s)
    have d := ((hd φ hφ).mul ha.csin.comp_ofReal).add
      (((hw φ hφ).hasDerivAt.const_mul s).mul ha.ccos.comp_ofReal)
    convert d using 1
    ring
  have bound := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := J) (f' := fun _ => (0:ℂ)) (C := 0)
    (fun φ hφ => (hJ φ hφ).hasDerivWithinAt) (fun _ _ => by simp)
    (right_mem_Icc.mpr hb) (left_mem_Icc.mpr hb)
  rw [zero_mul] at bound
  have h : J 0 = J b := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  simpa [J, hu] using h

/-- The Dirichlet value at the upper ray is zero and the angular derivative at
the lower ray is `-a`. The response on the lower ray is the stream multiplier. -/
theorem sector_response {x : ℝ} {W : ℝ → ℂ} {a : ℂ}
    (hc : Complex.cos (((shift x + 1)* Real.pi) / 2) ≠ 0)
    (hw : ∀ φ ∈ Icc (0:ℝ) (Real.pi/2), DifferentiableAt ℝ W φ)
    (hd : ∀ φ ∈ Icc (0:ℝ) (Real.pi/2), HasDerivAt (deriv W) (- (shift x+1)^2 * W φ) φ)
    (ht : deriv W 0 = -a) (hu : W (Real.pi/2) = 0) :
    W 0 = factor x * a := by
  have hs : shift x + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [shift] at h
  have h := sector_identity (s := shift x + 1) (by positivity) hw hd hu
  rw [ht, Complex.ofReal_div, Complex.ofReal_ofNat, ← mul_div_assoc] at h
  rw [factor, Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination h

end DSQG.Fisher
