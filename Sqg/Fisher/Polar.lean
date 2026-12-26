/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Angle
public import Sqg.Fisher.Sector
public import Sqg.Fisher.Sign

/-!
# The stream multiplier follows from a harmonic problem on a quadrant

The harmonic function on the quadrant is r H(z,r) - a r. Write r = exp(t) cos φ
and z = exp(t) sin φ. Removing exp(3t/2) gives the equation and the two boundary
conditions below. At the base the normalized stream is exp(-t/2)(g(t)-a).
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open Set MeasureTheory FourierTransform
open scoped SchwartzMap

def op (b : ℝ) (u : RFun) (t : ℝ) : ℝ := deriv u t + b * u t

def Rapid (u : RFun) : Prop := ∃ v : 𝓢(ℝ, ℂ), ∀ t, v t = (u t : ℂ)

/-- Mixed angular problem, including the differentiation and decay hypotheses. -/
structure Polar (f g : RFun) (a : ℝ) (W U V : Lift) : Prop where
  first : AngleRegular W U
  second : AngleRegular U V
  smooth (φ) (hφ : φ ∈ Icc (0:ℝ) (Real.pi/2)) : Differentiable ℝ (W φ)
  smooth' (φ) (hφ : φ ∈ Icc (0:ℝ) (Real.pi/2)) : Differentiable ℝ (deriv (W φ))
  rapid (φ) (hφ : φ ∈ Icc (0:ℝ) (Real.pi/2)) : Rapid (W φ)
  harmonic (φ) (hφ : φ ∈ Icc (0:ℝ) (Real.pi/2)) :
    V φ = fun t => -op (3/2) (op (3/2) (W φ)) t
  lower : U 0 = fun t => -center f t
  upper : W (Real.pi/2) = fun _ => 0
  base : W 0 = fun t => Real.exp (-t/2) * (g t - a)

variable {f g : RFun} {a : ℝ} {W U V : Lift}

private def smOp (b : ℝ) (w : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ w + (b:ℂ) • w

private theorem smOp_apply (b : ℝ) {w : 𝓢(ℝ, ℂ)} (hw : ∀ t, w t = (f t : ℂ))
    (hd : Differentiable ℝ f) (t : ℝ) : smOp b w t = (op b f t : ℂ) := by
  change deriv (⇑w) t + (b:ℂ) * w t = _
  rw [show ⇑w = fun t => (f t : ℂ) from funext hw, (hd t).hasDerivAt.ofReal_comp.deriv, op]
  push_cast
  rfl

private theorem smOp_fourier (b : ℝ) (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (smOp b w) ξ = (b + (2*Real.pi*ξ:ℝ) * Complex.I) * 𝓕 w ξ := by
  have hdu : Integrable (deriv (⇑w)) := (SchwartzMap.derivCLM ℂ ℂ w).integrable
  rw [smOp, FourierTransform.fourier_add, fourier_smul]
  change 𝓕 (deriv (⇑w)) ξ + (b:ℂ) * 𝓕 w ξ = _
  rw [Real.fourier_deriv w.integrable w.differentiable hdu]
  change 2 * Real.pi * Complex.I * (ξ:ℂ) * 𝓕 w ξ + (b:ℂ) * 𝓕 w ξ = _
  push_cast
  ring

theorem Rapid.op2 (hr : Rapid f) (hd : Differentiable ℝ f)
    (hd' : Differentiable ℝ (deriv f)) (b ξ : ℝ) :
    Rapid (op b (op b f)) ∧ ft (op b (op b f)) ξ =
      (b + (2*Real.pi*ξ:ℝ) * Complex.I)^2 * ft f ξ := by
  obtain ⟨w, hw⟩ := hr
  have hp : Differentiable ℝ (op b f) := hd'.add (hd.const_mul b)
  have hei := smOp_apply b (smOp_apply b hw hd) hp
  refine ⟨⟨_, hei⟩, ?_⟩
  rw [ft, ft, ← funext hei, ← funext hw]
  change 𝓕 (smOp b (smOp b w)) ξ = _ * 𝓕 w ξ
  rw [smOp_fourier, smOp_fourier]
  ring

theorem ft_neg (f : RFun) (ξ : ℝ) : ft (fun t => -f t) ξ = -ft f ξ := by
  simp [ft, Real.fourier_eq, integral_neg]

private theorem base_once (a : ℝ) (hd : Differentiable ℝ g) :
    op (1/2) (fun t => Real.exp (-t/2) * (g t - a)) =
    fun t => Real.exp (-t/2) * deriv g t := by
  funext t
  have hdv := (((hasDerivAt_id' t).neg.div_const 2).exp.mul
    ((hd t).hasDerivAt.sub_const a))
  unfold op
  simp only [Pi.mul_def, Pi.neg_apply] at hdv
  rw [hdv.deriv]
  ring

theorem Polar.base_pair (hp : Polar f g a W U V) (dg : Differentiable ℝ g)
    (ddg : Differentiable ℝ (deriv g)) :
    op (1/2) (op (1/2) (W 0)) = right g := by
  rw [hp.base, base_once a dg]
  simpa only [sub_zero] using! base_once 0 ddg

private theorem Polar.angular_ode (hp : Polar f g a W U V) (ξ φ : ℝ)
    (hφ : φ ∈ Icc (0:ℝ) (Real.pi/2)) :
    HasDerivAt (deriv (fun z => ft (W z) ξ))
      (-(shift (2*Real.pi*ξ) + 1)^2 * ft (W φ) ξ) φ := by
  have he := angle_twice hp.first hp.second ξ φ hφ
  rw [hp.harmonic φ hφ, ft_neg,
    ((hp.rapid φ hφ).op2 (hp.smooth φ hφ) (hp.smooth' φ hφ) (3/2) ξ).2] at he
  convert he using 1
  simp only [shift]
  push_cast
  ring

theorem Polar.base_transform (hp : Polar f g a W U V) (ξ : ℝ) :
    ft (W 0) ξ = factor (2*Real.pi*ξ) * ft (center f) ξ := by
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) (Real.pi/2) := ⟨le_rfl, by positivity⟩
  apply sector_response (W := fun φ => ft (W φ) ξ) (sector_cos_ne _)
    (fun φ hφ => (angle_deriv hp.first ξ φ hφ).differentiableAt) (hp.angular_ode ξ)
  · rw [(angle_deriv hp.first ξ 0 hzero).deriv, hp.lower, ft_neg]
  · rw [hp.upper]
    simp [ft, Real.fourier_eq]

theorem Polar.stream (hp : Polar f g a W U V) (dg : Differentiable ℝ g)
    (ddg : Differentiable ℝ (deriv g)) : Rapid (right g) ∧ StreamLaw f g := by
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) (Real.pi/2) := ⟨le_rfl, by positivity⟩
  have he (ξ : ℝ) := (hp.rapid 0 hzero).op2 (hp.smooth 0 hzero) (hp.smooth' 0 hzero)
    (1/2) ξ
  constructor
  · rw [← hp.base_pair dg ddg]
    exact (he 0).1
  intro ξ
  rw [← hp.base_pair dg ddg, (he ξ).2, hp.base_transform]
  simp only [shift]
  push_cast
  ring

end DSQG.Fisher

