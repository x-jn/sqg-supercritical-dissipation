/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetLimits
public import Sqg.Profile.SheetContinuity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Backward profiles affine in the first planar coordinate

The physical extensions are specified by the dimension shift
U(t,x,y) = x y V(t,y e₁). The fractional operator is the actual integral
of the vertical differences of U. The point y = 0 is included by
continuity, without dividing by a coordinate on the axis.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology MeasureTheory
variable {β ν c : ℝ} {H V : Upper 3 → ℝ}

abbrev axisVector : Space 3 := EuclideanSpace.single 0 1
def axis (y : ℝ) : Space 3 := y • axisVector

@[simp] theorem axis_zero : axis 0 = 0 := zero_smul _ _

theorem axis_continuous : Continuous axis := continuous_id.smul continuous_const

theorem axis_diff (y : ℝ) : HasDerivAt axis axisVector y := by
  simpa only [one_smul] using! (hasDerivAt_id' y).smul_const axisVector

@[simp] theorem norm_axis (y : ℝ) : ‖axis y‖ = |y| := by
  have h : ‖axisVector‖ = 1 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  rw [axis,norm_smul,h,mul_one,Real.norm_eq_abs]

/-- Rotational symmetry of a scalar on the three-dimensional base. -/
def RadialTrace (F : Space 3 → ℝ) : Prop := ∀ z, F z = F (axis ‖z‖)

def planeAt (V : Upper 3 → ℝ) (t x y : ℝ) : ℝ :=
  x * y * V (atHeight t (axis y))

def plane (V : Upper 3 → ℝ) : ℝ → ℝ → ℝ := planeAt V 0

def planeKernel (β : ℝ) (V : Upper 3 → ℝ) (x y t : ℝ) : ℝ :=
  (plane V x y - planeAt V t x y) * t ^ (-(1+β))

def planeDissipation (β : ℝ) (V : Upper 3 → ℝ) (x y : ℝ) : ℝ :=
  (β / Real.Gamma (1-β)) * ∫ t in Ioi (0 : ℝ), planeKernel β V x y t

def planeResidual (β ν c : ℝ) (H V : Upper 3 → ℝ) (x y : ℝ) : ℝ :=
  let θ := plane V
  let ψ := plane H
  let θx := deriv (fun r => θ r y) x
  let θy := deriv (θ x) y
  let ψx := deriv (fun r => ψ r y) x
  let ψy := deriv (ψ x) y
  show ℝ from -(c-1)*θ x y + c*(x*θx + y*θy) + (-ψy*θx + ψx*θy) + ν*planeDissipation β V x y

theorem planeKernel_eq (β : ℝ) (V : Upper 3 → ℝ) (x y : ℝ) :
    planeKernel β V x y = fun t => (x*y) * integrand β V (axis y) t := by
  funext t
  simp only [planeKernel,plane,planeAt,integrand,boundary]
  ring

theorem Extension.integrable_plane (h : Extension H V) (hb : 0 < β) (hu : β < 1)
    (x y : ℝ) : IntegrableOn (planeKernel β V x y) (Ioi 0) := by
  rw [planeKernel_eq]
  exact (h.integrable hb hu _).integrable.const_mul (x*y)

theorem planeDissipation_eq (β : ℝ) (V : Upper 3 → ℝ) (x y : ℝ) :
    planeDissipation β V x y = x*y*fractional β V (axis y) := by
  rw [planeDissipation,planeKernel_eq,integral_const_mul,fractional,mul_left_comm]

theorem plane_dx (V : Upper 3 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r => plane V r y) (y * boundary V (axis y)) x := by
  simpa only [one_mul] using!
    ((hasDerivAt_id' x).mul_const y).mul_const (boundary V (axis y))

theorem plane_dy (hd : Differentiable ℝ (boundary V)) (x y : ℝ) :
    HasDerivAt (plane V x) (x * (boundary V (axis y) + radial (boundary V) (axis y))) y := by
  have hh := (hd (axis y)).hasFDerivAt.comp_hasDerivAt y (axis_diff y)
  have hx := ((hasDerivAt_id' y).const_mul x).mul hh
  have he : x * (boundary V (axis y) + radial (boundary V) (axis y)) =
      x*1*(boundary V ∘ axis) y + x*y*fderiv ℝ (boundary V) (axis y) axisVector := by
    rw [radial,show fderiv ℝ (boundary V) (axis y) (axis y) =
      y * fderiv ℝ (boundary V) (axis y) axisVector by
        exact map_smul (fderiv ℝ (boundary V) (axis y)) y axisVector]
    simp only [Function.comp_apply]
    ring
  rw [he]
  exact hx

theorem planeResidual_eq (hdF : Differentiable ℝ (boundary V))
    (hdG : Differentiable ℝ (boundary H)) (β ν c x y : ℝ) :
    planeResidual β ν c H V x y = x*y*residual β ν c H V (axis y) := by
  unfold planeResidual
  dsimp only
  rw [(plane_dx V x y).deriv,(plane_dx H x y).deriv,(plane_dy hdF x y).deriv,
    (plane_dy hdG x y).deriv,planeDissipation_eq,residual]
  change -(c-1)*(x*y*boundary V (axis y)) + _ + _ + _ = _
  ring

theorem Extension.plane_normal (h : Extension H V) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => planeAt H s x y) (-planeAt V t x y) t := by
  simpa only [planeAt,mul_neg] using (h.normal (axis y) t ht).const_mul (x*y)

theorem Extension.residual_continuous_origin (h : Extension H V) (hb : 0 < β) (hu : β < 1)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0)) (ν c : ℝ) :
    ContinuousAt (residual β ν c H V) 0 := by
  have huF : Continuous (radial (boundary V)) :=
    (hdF.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have huG : Continuous (radial (boundary H)) :=
    (hdG.continuous_fderiv one_ne_zero).clm_apply continuous_id
  exact (((continuous_const.mul hdF.continuous).add
    ((continuous_const.add hdG.continuous).mul huF)).sub
      (huG.mul hdF.continuous)).continuousAt.add
        (continuousAt_const.mul (h.fractional_continuousAt hb hu hs))

theorem Extension.signed_plane_residual (h : Extension H V)
    (hA : ∀ y, 0 ≤ c + boundary H y) (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hrF : RadialTrace (boundary V)) (hrG : RadialTrace (boundary H))
    (hp : ∃ y, 0 < boundary V y) :
    ∃ y : ℝ, 0 < y ∧ 0 < planeResidual β ν c H V 1 y := by
  have hF := hdF.differentiable one_ne_zero
  have hG := hdG.differentiable one_ne_zero
  obtain ⟨ε,_,⟨z,hm⟩,ht⟩ := h.shifted_gap hA hb hu hc hn hF hdG hp
  have he : ratio (c+ε) H V z = ratio (c+ε) H V (axis ‖z‖) := by
    rw [ratio,hrF z,hrG z]; rfl
  rw [he] at hm
  have hpos := ht _ hm
  suffices hh : ∃ y : ℝ, 0 < y ∧ 0 < residual β ν c H V (axis y) by
    obtain ⟨y,hy,hy'⟩ := hh
    exact ⟨y,hy,by rw [planeResidual_eq hF hG]; exact mul_pos (by positivity) hy'⟩
  rcases (norm_nonneg z).eq_or_lt with he₀ | hp₀
  · rw [← he₀] at hpos
    have hc₀ : ContinuousAt (fun r => residual β ν c H V (axis r)) 0 := by
      have ht := h.residual_continuous_origin hb hu hdF hdG hs ν c
      exact (show ContinuousAt (residual β ν c H V) (axis 0) by simpa using ht).comp
        axis_continuous.continuousAt
    have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < residual β ν c H V (axis y) :=
      (hc₀.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
    have hpos' : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
    exact (hpos'.and hev).exists
  · exact ⟨_,hp₀,hpos⟩

theorem Extension.positive_plane_residual (h : Extension H V)
    (hf : ∀ y, 0 ≤ boundary V y) (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hrF : RadialTrace (boundary V)) (hrG : RadialTrace (boundary H))
    (hp : ∃ y, 0 < boundary V y) :
    ∃ y : ℝ, 0 < y ∧ 0 < planeResidual β ν c H V 1 y :=
  h.signed_plane_residual (fun y => (h.den_pos hf hc y).le) hb hu hc hn hdF hdG hs hrF hrG hp

theorem Extension.no_plane_profile (h : Extension H V)
    (hf : ∀ y, 0 ≤ boundary V y) (hb : 0 < β) (hu : β < 1) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hrF : RadialTrace (boundary V)) (hrG : RadialTrace (boundary H))
    (he : ∀ x y, planeResidual β ν β⁻¹ H V x y = 0) :
    boundary V = 0 ∧ ∀ x y, plane V x y = 0 := by
  have hz : boundary V = 0 := by
    funext z
    refine le_antisymm (le_of_not_gt (fun hp => ?_)) (hf z)
    obtain ⟨y,_,hy⟩ := h.positive_plane_residual hf hb hu (inv_pos.mpr hb)
      hn hdF hdG hs hrF hrG ⟨z,hp⟩
    exact hy.ne' (he _ _)
  refine ⟨hz,fun x y => ?_⟩
  change x*y*boundary V (axis y) = 0
  rw [hz,Pi.zero_apply,mul_zero]

end DSQG.Profile.Sheet
