/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example

/-!
# The harmonic equations for the pole below the boundary

The logarithmic radius is t and the vertical distance to the pole is 1 + z.
The derivative formulae are valid on the entire chart. Positivity is used
only in the upper half-space.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

private theorem jet_Dt (z t : ℝ) :
    HasDerivAt (D z) (2 * Real.exp t ^ 2) t := by
  convert (((Real.hasDerivAt_exp t).fun_pow 2).const_add ((1 + z) ^ 2)) using 1
  · rfl
  norm_num
  ring

private theorem jet_Dz (z t : ℝ) :
    HasDerivAt (fun u => D u t) (2 * (1 + z)) z := by
  convert ((((hasDerivAt_id' z).const_add 1).fun_pow 2).add_const (Real.exp t ^ 2)) using 1
  · rfl
  norm_num

private def jet_r (z t : ℝ) := -8 * (1 + z) * Real.exp t ^ 2 / D z t ^ 3

private def jet_rr (z t : ℝ) :=
  -16 * (1+z) * Real.exp t ^ 2 / D z t ^ 3 + 48 * (1+z) * Real.exp t ^ 4 / D z t ^ 4

private def jet_rrr (z t : ℝ) :=
  -32 * (1+z) * Real.exp t ^ 2 / D z t ^ 3 + 288 * (1+z) * Real.exp t ^ 4 / D z t ^ 4 -
    384 * (1+z) * Real.exp t ^ 6 / D z t ^ 5

private def jet_z (z t : ℝ) := 2 / D z t ^ 2 - 8 * (1+z)^2 / D z t ^ 3

private def jet_zz (z t : ℝ) := -24 * (1+z) / D z t ^ 3 + 48 * (1+z)^3 / D z t ^ 4

private def jet_zr (z t : ℝ) :=
  -8 * Real.exp t ^ 2 / D z t ^ 3 + 48 * (1+z)^2 * Real.exp t ^ 2 / D z t ^ 4

private def jet_zzr (z t : ℝ) :=
  144 * (1+z) * Real.exp t ^ 2 / D z t ^ 4 - 384 * (1+z)^3 * Real.exp t ^ 2 / D z t ^ 5

private theorem jet_dr (z t : ℝ) : HasDerivAt (V z) (jet_r z t) t := by
  have hp := D_pos z t
  have h := (hasDerivAt_const t (2 * (1 + z))).fun_div
    ((jet_Dt z t).fun_pow 2) (pow_ne_zero _ hp.ne')
  convert h using 1
  · rfl
  unfold jet_r
  norm_num
  field_simp
  ring

private theorem jet_drr (z t : ℝ) : HasDerivAt (jet_r z) (jet_rr z t) t := by
  have hp := D_pos z t
  have h := (((Real.hasDerivAt_exp t).fun_pow 2).const_mul (-8 * (1 + z))).fun_div
    ((jet_Dt z t).fun_pow 3) (pow_ne_zero _ hp.ne')
  convert h using 1
  · rfl
  unfold jet_rr
  norm_num
  field_simp
  ring

private theorem jet_drrr (z t : ℝ) : HasDerivAt (jet_rr z) (jet_rrr z t) t := by
  have hp := D_pos z t
  have hu := (((Real.hasDerivAt_exp t).fun_pow 2).const_mul (-16 * (1 + z))).fun_div
    ((jet_Dt z t).fun_pow 3) (pow_ne_zero _ hp.ne')
  have hv := (((Real.hasDerivAt_exp t).fun_pow 4).const_mul (48 * (1 + z))).fun_div
    ((jet_Dt z t).fun_pow 4) (pow_ne_zero _ hp.ne')
  convert hu.add hv using 1
  · rfl
  unfold jet_rrr
  norm_num
  field_simp
  ring

private theorem jet_dz (z t : ℝ) : HasDerivAt (fun x => V x t) (jet_z z t) z := by
  have hp := D_pos z t
  have h := (((hasDerivAt_id' z).const_add 1).const_mul 2).fun_div
    ((jet_Dz z t).fun_pow 2) (pow_ne_zero _ hp.ne')
  convert h using 1
  · rfl
  unfold jet_z
  norm_num
  field_simp
  ring

private theorem jet_dzz (z t : ℝ) : HasDerivAt (fun x => jet_z x t) (jet_zz z t) z := by
  have hp := D_pos z t
  have hu := (hasDerivAt_const z (2 : ℝ)).fun_div
    ((jet_Dz z t).fun_pow 2) (pow_ne_zero _ hp.ne')
  have hv := ((((hasDerivAt_id' z).const_add 1).fun_pow 2).const_mul 8).fun_div
    ((jet_Dz z t).fun_pow 3) (pow_ne_zero _ hp.ne')
  convert hu.sub hv using 1
  · rfl
  unfold jet_zz
  norm_num
  field_simp
  ring

private theorem jet_dzr (z t : ℝ) : HasDerivAt (fun x => jet_r x t) (jet_zr z t) z := by
  have hp := D_pos z t
  have h := ((((hasDerivAt_id' z).const_add 1).const_mul (-8)).mul_const (Real.exp t ^ 2)).fun_div
    ((jet_Dz z t).fun_pow 3) (pow_ne_zero _ hp.ne')
  convert h using 1
  · rfl
  unfold jet_zr
  norm_num
  field_simp
  ring

private theorem jet_dzzr (z t : ℝ) :
    HasDerivAt (fun x => jet_zr x t) (jet_zzr z t) z := by
  have hp := D_pos z t
  have hu := (hasDerivAt_const z (-8 * Real.exp t ^ 2)).fun_div
    ((jet_Dz z t).fun_pow 3) (pow_ne_zero _ hp.ne')
  have hv := (((((hasDerivAt_id' z).const_add 1).fun_pow 2).const_mul 48).mul_const
    (Real.exp t ^ 2)).fun_div ((jet_Dz z t).fun_pow 4) (pow_ne_zero _ hp.ne')
  convert hu.add hv using 1
  · rfl
  unfold jet_zzr
  norm_num
  field_simp
  ring

private theorem jet_weight (t : ℝ) : Real.exp (-2 * t) = (Real.exp t ^ 2)⁻¹ := by
  rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, sq]

private theorem jet_L (z t : ℝ) :
    jet_zz z t + Real.exp (-2*t) * (jet_rr z t + jet_r z t) = 0 := by
  rw [jet_weight]
  unfold jet_zz jet_rr jet_r
  have h := D_pos z t
  field_simp
  unfold D
  ring

private theorem jet_Lr (z t : ℝ) :
    jet_zzr z t + Real.exp (-2*t) * (jet_rrr z t + jet_rr z t) =
      2 * Real.exp (-2*t) * (jet_rr z t + jet_r z t) := by
  rw [jet_weight]
  unfold jet_zzr jet_rrr jet_rr jet_r
  have h := D_pos z t
  field_simp
  unfold D
  ring

/-- The pole realizes all pointwise harmonic and differentiated equations
used in the radial Fisher inequality. -/
theorem jets (z t : ℝ) (hz : 0 < z) : Jet V z t := by
  have hr : atLog V = jet_r := funext fun u => funext fun x => (jet_dr u x).deriv
  have hrr : atLog jet_r = jet_rr := funext fun u => funext fun x => (jet_drr u x).deriv
  have hrrr : atLog jet_rr = jet_rrr := funext fun u => funext fun x => (jet_drrr u x).deriv
  have hv : az V = jet_z := funext fun u => funext fun x => (jet_dz u x).deriv
  have hvv : az jet_z = jet_zz := funext fun u => funext fun x => (jet_dzz u x).deriv
  have hvr : az jet_r = jet_zr := funext fun u => funext fun x => (jet_dzr u x).deriv
  have hvvr : az jet_zr = jet_zzr := funext fun u => funext fun x => (jet_dzzr u x).deriv
  constructor
  · have hd := D_pos z t
    unfold V
    positivity
  · exact (jet_dr z t).differentiableAt
  · rw [hr]
    exact (jet_drr z t).differentiableAt
  · rw [hr, hrr]
    exact (jet_drrr z t).differentiableAt
  · exact (jet_dz z t).differentiableAt
  · rw [hv]
    exact (jet_dzz z t).differentiableAt
  · rw [hr]
    exact (jet_dzr z t).differentiableAt
  · rw [hr, hvr]
    exact (jet_dzzr z t).differentiableAt
  · rw [Laplace, hv, hvv, hr, hrr]
    exact jet_L z t
  · rw [hr, Laplace, hvr, hvvr, hrr, hrrr]
    exact jet_Lr z t

end DSQG.Fisher.Pole
