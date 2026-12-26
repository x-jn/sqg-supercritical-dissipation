/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Resolvent
public import Sqg.Transport.Convolution
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The positive fractional power on periodic functions

The scalar integral representation of xᵖ for 0 < p < 1 is applied at x = |k|².
A second absolute Fourier moment dominates every resolvent integral.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter MeasureTheory

variable {a : Field} {p t β : ℝ}

/-- Positive normalization for the fractional power formula. -/
def balNorm (p : ℝ) : ℝ := ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t 1

theorem balNorm_pos (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < balNorm p :=
  Real.integral_rpowIntegrand₀₁_one_pos hp

def balValue (p : ℝ) (a : Field) (x : Point) (t : ℝ) : ℝ :=
  t ^ p * (t⁻¹ * scalar a x - scalar (ellRes t a) x)

private def balTerm (p : ℝ) (a : Field) (x : Point) (k : Mode) (t : ℝ) : ℝ :=
  Real.rpowIntegrand₀₁ p t (radius k ^ 2) * (a k * phase k x).re

private def balBound (p : ℝ) (a : Field) (k : Mode) (t : ℝ) : ℝ :=
  Real.rpowIntegrand₀₁ p t 1 * ((1 + radius k)^2 * ‖a k‖)

private theorem balBound_le (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) (k : Mode) :
    Real.rpowIntegrand₀₁ p t (radius k ^ 2) ≤
      Real.rpowIntegrand₀₁ p t 1 * (1 + radius k)^2 := by
  have hn := Real.rpowIntegrand₀₁_nonneg hp.1 ht.le zero_le_one
  by_cases hk : k = 0
  · simpa [hk] using hn
  have hr := one_le_radius hk
  have hs : 1 ≤ radius k ^ 2 := one_le_pow₀ hr
  calc
    _ ≤ Real.rpowIntegrand₀₁ p t 1 * radius k ^ 2 := by
      rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le (sq_nonneg _),
        Real.rpowIntegrand₀₁_eq_pow_div hp ht.le zero_le_one, mul_one, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right hs _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_nonneg k) (le_add_of_nonneg_left zero_le_one) 2) hn

private theorem balTerm_bound (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 < t)
    (a : Field) (x : Point) (k : Mode) : ‖balTerm p a x k t‖ ≤ balBound p a k t := by
  rw [balTerm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp.1 ht.le (sq_nonneg _)), balBound, ← mul_assoc]
  refine mul_le_mul (balBound_le hp ht k) ?_ (abs_nonneg _) (mul_nonneg
    (Real.rpowIntegrand₀₁_nonneg hp.1 ht.le zero_le_one) (sq_nonneg _))
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_phase, mul_one])

private theorem hasSum_balTerm (ha : Rapid a) (ht : 0 < t) (p : ℝ) (x : Point) :
    HasSum (fun k => balTerm p a x k t) (balValue p a x t) := by
  have h := ((ha.hasSum_scalar x).mul_left t⁻¹).sub ((ha.ellRes ht).hasSum_scalar x)
  refine (h.mul_left (t ^ p)).congr_fun fun k => ?_
  simp only [balTerm, Real.rpowIntegrand₀₁, ellRes, mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Both integrability and the exact normalization are part of the result. -/
theorem Rapid.balRepresentation (ha : Rapid a) (hp : p ∈ Ioo (0 : ℝ) 1) (x : Point) :
    IntegrableOn (balValue p a x) (Ioi 0) ∧
    (∫ t in Ioi 0, balValue p a x t) = balNorm p * scalar (DSQG.diss (2*p) a) x := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hp' : 0 < p := hp.1
  have hmeas : ∀ k, AEStronglyMeasurable (balTerm p a x k) μ := fun k =>
    (Real.aestronglyMeasurable_rpowIntegrand₀₁ hp (sq_nonneg (radius k))).mul_const _
  have hsum : ∀ t, Summable (fun k => balBound p a k t) :=
    fun t => (ha 2).mul_left (Real.rpowIntegrand₀₁ p t 1)
  have hdom : Integrable (fun t => ∑' k, balBound p a k t) μ := by
    simp only [balBound, tsum_mul_left]
    exact (Real.integrableOn_rpowIntegrand₀₁_Ioi hp zero_le_one).mul_const _
  have hbound : ∀ k, ∀ᵐ t ∂μ, ‖balTerm p a x k t‖ ≤ balBound p a k t :=
    fun k => ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => balTerm_bound hp ht a x k
  have hval : ∀ᵐ t ∂μ, HasSum (fun k => balTerm p a x k t) (balValue p a x t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => hasSum_balTerm ha ht p x
  constructor
  · refine hdom.mono' ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Mode))
        (f := fun s t => ∑ k ∈ s, balTerm p a x k t) ?_ hval
      intro s
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => hmeas k
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        (hasSum_balTerm ha ht p x).norm_le_of_bounded (hsum t).hasSum (balTerm_bound hp ht a x)
  · have h := hasSum_integral_of_dominated_convergence
      (balBound p a) hmeas hbound (Eventually.of_forall hsum) hdom hval
    have hd := ((ha.diss (show 0 ≤ 2 * p by positivity)).hasSum_scalar x).mul_left (balNorm p)
    refine h.unique (hd.congr_fun fun k => ?_)
    change (∫ t in Ioi 0, balTerm p a x k t) = _
    simp only [balTerm, integral_mul_const,
      Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hp (sq_nonneg (radius k))]
    rw [← Real.rpow_natCast_mul (radius_nonneg k)]
    simp only [balNorm, DSQG.diss, Nat.cast_ofNat, mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- Nonnegative fractional Laplacian at a global maximum of the scalar.
The proof covers the full range 0 < β < 2 for the static estimate. -/
theorem Rapid.diss_at_max (ha : Rapid a) (hb : 0 < β) (hu : β < 2) {x : Point}
    (hm : ∀ z, scalar a z ≤ scalar a x) : 0 ≤ scalar (DSQG.diss β a) x := by
  have hp : β / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  apply nonneg_of_mul_nonneg_right _ (balNorm_pos hp)
  have h := (ha.balRepresentation hp x).2
  rw [mul_div_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)] at h
  rw [← h]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  exact mul_nonneg (Real.rpow_nonneg ht'.le _) (sub_nonneg.mpr
    ((le_inv_mul_iff₀ ht').mpr (ha.resolvent_at_max ht' hm)))

end DSQG
