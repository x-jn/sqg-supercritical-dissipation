/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Base
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The radial transport pairing

The factor from differentiating the scalar in logarithmic radius is the
negative conjugate of the shift in the stream multiplier. Plancherel then
expresses the real pairing as a weighted Fourier mass.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory FourierTransform
open scoped SchwartzMap ComplexInnerProductSpace ComplexConjugate

private def shiftedDeriv (u : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ u - (1/2 : ℂ) • u

private theorem shiftedDeriv_apply {f : RFun} {u : 𝓢(ℝ, ℂ)}
    (hf : Differentiable ℝ f) (hu : ∀ t, u t = (center f t : ℂ)) (t : ℝ) :
    shiftedDeriv u t = (left f t : ℂ) := by
  have h := (((hasDerivAt_id' t).div_const 2).exp.mul (hf t).hasDerivAt).ofReal_comp
  change deriv (⇑u) t - (1/2 : ℂ) * u t = _
  rw [show (⇑u) = (fun y => (Real.exp (y/2) * f y : ℝ) : ℝ → ℂ) from funext hu]
  simp only [Pi.mul_apply] at h
  rw [h.deriv]
  simp only [left]
  push_cast
  ring

private theorem shiftedDeriv_fourier (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (shiftedDeriv u) ξ = -conj (shift (2*Real.pi*ξ)) * 𝓕 u ξ := by
  have hdu : Integrable (deriv (⇑u)) :=
    (SchwartzMap.derivCLM ℂ ℂ u).integrable
  rw [shiftedDeriv, fourier_sub, fourier_smul]
  change 𝓕 (deriv (⇑u)) ξ - (1/2 : ℂ) * 𝓕 u ξ = _
  rw [Real.fourier_deriv u.integrable u.differentiable hdu]
  change 2 * Real.pi * Complex.I * (ξ:ℂ) * 𝓕 u ξ - (1/2 : ℂ) * 𝓕 u ξ = _
  simp only [shift, map_add, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem inner_integrable (u v : 𝓢(ℝ, ℂ)) :
    Integrable (fun t => ⟪u t, v t⟫) := by
  have h := (u.memLp 2 two_ne_zero volume).norm.integrable_mul
    (v.memLp 2 two_ne_zero volume).norm
  refine h.mono' ?_ ?_
  · exact (u.continuous.inner v.continuous).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => norm_inner_le_norm _ _

private theorem symbol_pairing (x : ℝ) (a : ℂ) :
    (⟪-conj (shift x)*a, (shift x)^2 * factor x * a⟫).re =
      signSymbol x * Complex.normSq a := by
  rw [RCLike.inner_apply', map_mul, map_neg, starRingEnd_self_apply]
  have hm : -shift x * conj a * (shift x ^ 2 * factor x * a) =
      (-(shift x)^3 * factor x) * (a * conj a) := by ring
  rw [hm, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rfl

private theorem real_pairing {f g : RFun} {u v : 𝓢(ℝ, ℂ)}
    (hf : Differentiable ℝ f) (hu : ∀ t, u t = (center f t : ℂ))
    (hv : ∀ t, v t = (right g t : ℂ)) :
    (fun t => deriv f t * deriv (deriv g) t) =
    (fun t => RCLike.re ⟪shiftedDeriv u t, v t⟫) := by
  funext t
  rw [shiftedDeriv_apply hf hu, hv, RCLike.inner_apply', Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  change _ = left f t * right g t
  rw [left, right]
  calc
    _ = Real.exp (t/2 + -t/2) * (deriv f t * deriv (deriv g) t) := by
      rw [show t/2 + -t/2 = 0 by ring, Real.exp_zero, one_mul]
    _ = _ := by rw [Real.exp_add]; ring

/-- Integrability and the sign of the paired logarithmic derivatives. -/
theorem pair_nonneg {f g : RFun} (hf : Differentiable ℝ f)
    (hc : ∃ u : 𝓢(ℝ, ℂ), ∀ t, u t = (center f t : ℂ))
    (hv : ∃ v : 𝓢(ℝ, ℂ), ∀ t, v t = (right g t : ℂ))
    (hl : StreamLaw f g) (hs : ∀ x, 0 < signSymbol x) :
    Integrable (fun t => deriv f t * deriv (deriv g) t) ∧
      0 ≤ ∫ t, deriv f t * deriv (deriv g) t := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := hv
  rw [real_pairing hf hu hv]
  refine ⟨(inner_integrable _ _).re, ?_⟩
  rw [integral_re (inner_integrable _ _),
    ← SchwartzMap.integral_inner_fourier_fourier,
    ← integral_re (inner_integrable _ _)]
  apply integral_nonneg
  intro ξ
  have hvf : 𝓕 v ξ =
      shift (2*Real.pi*ξ)^2 * factor (2*Real.pi*ξ) * 𝓕 u ξ := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, funext hu, funext hv]
    exact hl ξ
  change 0 ≤ (⟪𝓕 (shiftedDeriv u) ξ, 𝓕 v ξ⟫).re
  rw [shiftedDeriv_fourier, hvf, symbol_pairing]
  exact mul_nonneg (hs _).le (Complex.normSq_nonneg _)

end DSQG.Fisher
