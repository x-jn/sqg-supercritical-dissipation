/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Base
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A first variation identity in logarithmic radius

For f positive the compressive transport has a useful divergence form after
testing it with the first variation of the weighted Fisher information.
-/

@[expose] public section
noncomputable section

namespace DSQG.Fisher

open MeasureTheory Filter Topology

variable {c ν : ℝ} {f g h : RFun}

def flux (c : ℝ) (f g : RFun) (t : ℝ) := (c - g t) * den f t

/-- Decay and regularity in logarithmic radius. -/
structure Endpoints (f g : RFun) : Prop where
  df : Differentiable ℝ f
  ddf : Differentiable ℝ (deriv f)
  dg : Differentiable ℝ g
  ddg : Differentiable ℝ (deriv g)
  decay : Tendsto f atTop (𝓝 0)
  leftLimit : ∃ a, Tendsto g atBot (𝓝 a)
  rightLimit : ∃ a, Tendsto g atTop (𝓝 a)
  densityLeft : Tendsto (den f) atBot (𝓝 0)
  densityRight : Tendsto (den f) atTop (𝓝 0)

theorem Endpoints.law_identity (hreg : Endpoints f g) (hp : ∀ t, 0 < f t)
    (c t : ℝ) :
    HasDerivAt (flux c f g)
      (lin f (law c f g) t - (1+c)*den f t - 2*(deriv f t * deriv (deriv g) t)) t := by
  have hf := (hreg.df t).hasDerivAt
  have hdf := (hreg.ddf t).hasDerivAt
  have hg := (hreg.dg t).hasDerivAt
  have hdg := (hreg.ddg t).hasDerivAt
  have hd : HasDerivAt (den f)
      ((2 * deriv f t * deriv (deriv f) t * f t - deriv f t ^ 2 * deriv f t) / f t ^ 2) t := by
    simpa using! (hdf.pow 2).div hf (hp t).ne'
  have he : HasDerivAt (law c f g)
      ((1+c)*deriv f t + (c-g t)*deriv (deriv f) t + deriv (deriv g) t*f t) t := by
    convert ((hf.const_mul (1+c)).add ((hg.const_sub c).mul hdf)).add (hdg.mul hf) using 1
    · rfl
    · ring
  convert (hg.const_sub c).mul hd using 1
  · rfl
  simp only [lin, he.deriv, den, law]
  have ht := (hp t).ne'
  field_simp
  ring

theorem Endpoints.den_pos (hreg : Endpoints f g) (hp : ∀ t, 0 < f t)
    (hi : Integrable (den f)) : 0 < ∫ t, den f t := by
  obtain ⟨x, hx⟩ : ∃ x, deriv f x ≠ 0 := by
    by_contra! hz
    have hcf : f = fun _ => f 0 := funext fun t => is_const_of_deriv_eq_zero hreg.df hz t 0
    have ht := hreg.decay
    rw [hcf] at ht
    exact (hp 0).ne (tendsto_nhds_unique ht tendsto_const_nhds)
  have hc : Continuous (den f) :=
    (hreg.ddf.continuous.pow 2).div hreg.df.continuous fun t => (hp t).ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hc hi
    (fun t => div_nonneg (sq_nonneg _) (hp t).le)
    (x := x) (div_ne_zero (pow_ne_zero _ hx) (hp x).ne')

theorem Endpoints.law_integral (hreg : Endpoints f g) (hp : ∀ t, 0 < f t)
    (hi : Integrable (den f))
    (hpq : Integrable (fun t => deriv f t * deriv (deriv g) t))
    (hl : Integrable (lin f (law c f g))) :
    (∫ t, lin f (law c f g) t) =
      (1+c) * (∫ t, den f t) + 2 * (∫ t, deriv f t * deriv (deriv g) t) := by
  obtain ⟨a, ha⟩ := hreg.leftLimit
  obtain ⟨b, hb⟩ := hreg.rightLimit
  have hleft : Tendsto (flux c f g) atBot (𝓝 0) := by
    simpa only [mul_zero] using! ((tendsto_const_nhds (x := c)).sub ha).mul hreg.densityLeft
  have hright : Tendsto (flux c f g) atTop (𝓝 0) := by
    simpa only [mul_zero] using! ((tendsto_const_nhds (x := c)).sub hb).mul hreg.densityRight
  have hd := integral_of_hasDerivAt_of_tendsto (hreg.law_identity hp c)
    ((hl.sub (hi.const_mul (1+c))).sub (hpq.const_mul 2)) hleft hright
  have hi₁ : Integrable (fun t => lin f (law c f g) t - (1+c)*den f t) := hl.sub (hi.const_mul (1+c))
  rw [integral_sub hi₁ (hpq.const_mul 2),
    integral_sub hl (hi.const_mul (1+c)), integral_const_mul, integral_const_mul] at hd
  linarith only [hd]

theorem lin_const_mul (f : RFun) (hd : Differentiable ℝ h) (a : ℝ) :
    lin f (fun t => a * h t) = fun t => a * lin f h t := by
  funext t
  simp only [lin, ((hd t).hasDerivAt.const_mul a).deriv]
  ring

theorem Endpoints.impossible (hreg : Endpoints f g) (hp : ∀ t, 0 < f t)
    (hi : Integrable (den f)) (hc : 0 < c) (hν : 0 ≤ ν)
    (hq : Integrable (fun t => deriv f t * deriv (deriv g) t) ∧
      0 ≤ ∫ t, deriv f t * deriv (deriv g) t)
    (hh : Differentiable ℝ h ∧ Integrable (lin f h) ∧ 0 ≤ ∫ t, lin f h t)
    (he : ∀ t, law c f g t + ν * h t = 0) : False := by
  have heq : law c f g = fun t => -ν * h t := by
    funext t
    linarith only [he t]
  have hlin : lin f (law c f g) = fun t => -ν * lin f h t := by
    rw [heq, lin_const_mul f hh.1]
  have hl : Integrable (lin f (law c f g)) := hlin.symm ▸ hh.2.1.const_mul (-ν)
  have hpos : 0 < ∫ t, lin f (law c f g) t := by
    rw [hreg.law_integral hp hi hq.1 hl]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by positivity) (hreg.den_pos hp hi))
      (mul_nonneg (by norm_num) hq.2)
  rw [hlin, integral_const_mul] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) hh.2.2)

end DSQG.Fisher

