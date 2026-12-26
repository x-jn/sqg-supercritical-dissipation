/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Law

/-!
# Affine profiles with an arbitrary additive function of the second variable

The slope has negative sign in the open first quadrant. We use the centered
vertical velocity, which vanishes on the axis for such a stream slope.
A constant horizontal translation can be included in the stream offset.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set

/-- Affine scalar with log-radial slope. Used only off the axis. -/
def plane (f h : RFun) (x y : ℝ) : ℝ := -x*y*f (Real.log y) + h y

/-- The entire similarity residual with additive offsets h, k and d in the
scalar, stream and fractional derivative, respectively. -/
def planarResidual (β ν : ℝ) (V : Lift) (g h k d : RFun) (x y : ℝ) : ℝ :=
  let T := plane (V 0) h
  let P := plane g k
  let tx := deriv (fun a => T a y) x
  let ty := deriv (fun b => T x b) y
  let ux := -deriv (fun b => P x b) y
  let uy := deriv (fun a => P a y) x
  (-(β⁻¹ - 1)) * T x y + β⁻¹ * (x * tx + y * ty) +
    ux * tx + uy * ty + ν * plane (diffusion β V) d x y

variable {β ν : ℝ} {V : Lift} {f g h k d : RFun} {x y : ℝ}

theorem plane_dx (f h : RFun) (x y : ℝ) :
    deriv (fun a => plane f h a y) x = -y * f (Real.log y) := by
  have he := ((((hasDerivAt_id' x).neg.mul_const y).mul_const
    (f (Real.log y))).add_const (h y))
  simp only [Pi.neg_apply, neg_one_mul] at he
  exact he.deriv

theorem plane_dy (hf : Differentiable ℝ f) (hy : 0 < y)
    (hh : DifferentiableAt ℝ h y) (x : ℝ) :
    deriv (fun b => plane f h x b) y =
      -x * (f (Real.log y) + deriv f (Real.log y)) + deriv h y := by
  have he := (hf (Real.log y)).hasDerivAt.comp y (Real.hasDerivAt_log hy.ne')
  have ha := (((hasDerivAt_id' y).const_mul (-x)).mul he).add hh.hasDerivAt
  simp only [Pi.add_def, Pi.mul_def, Function.comp_apply] at ha
  unfold plane
  rw [ha.deriv]
  field_simp
  ring


theorem difference (β ν : ℝ) (d : RFun) (he : Endpoints (V 0) g) (hy : 0 < y)
    (hh : DifferentiableAt ℝ h y) (hk : DifferentiableAt ℝ k y) (x : ℝ) :
    planarResidual β ν V g h k d x y - planarResidual β ν V g h k d 0 y =
      -x*y*residual β ν V g (Real.log y) := by
  simp only [planarResidual, plane_dx, plane_dy he.df hy hh, plane_dy he.dg hy hk]
  unfold plane residual law
  ring

theorem vanishes (he : Endpoints (V 0) g) (hh : DifferentiableOn ℝ h (Ioi 0))
    (hk : DifferentiableOn ℝ k (Ioi 0))
    (hp : ∀ x y : ℝ, 0 < y → planarResidual β ν V g h k d x y = 0) :
    ∀ t : ℝ, residual β ν V g t = 0 := by
  intro t
  have hy := Real.exp_pos t
  have hx := difference β ν d he hy
    (hh.differentiableAt (Ioi_mem_nhds hy)) (hk.differentiableAt (Ioi_mem_nhds hy)) 1
  rw [hp _ _ hy, hp _ _ hy, sub_self, Real.log_exp] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left (by positivity)

/-- The product in the definition of the planar residual is precisely the
fractional operator obtained by integrating the planar harmonic lift. -/
theorem plane_fractional (β x y : ℝ) (V : Lift) :
    plane (diffusion β V) 0 x y =
    (β / Real.Gamma (1-β)) * ∫ z in Ioi (0:ℝ),
      (plane (V 0) 0 x y - plane (V z) 0 x y) * z ^ (-(1+β)) := by
  have H (z : ℝ) : (plane (V 0) 0 x y - plane (V z) 0 x y) * z ^ (-(1+β)) =
      (-x*y) * jump β V z (Real.log y) := by
    simp only [plane, Pi.zero_apply, jump]
    ring
  simp_rw [H]
  rw [integral_const_mul]
  simp only [plane, Pi.zero_apply, diffusion]
  ring

end DSQG.Fisher

