/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetPrimitive
public import Sqg.Profile.SheetRatio
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nonlinear dissipation at a contact point

Write m for the maximum of F/(c+G). At a contact y comparison implies
V(t,y) ≤ m(c+H(t,y)). Thus c+H(t,y) ≥ (c+G(y)) exp(-mt).
This does not directly order V and F(y) exp(-mt). Integrating by parts
with their ordered primitives instead gives Λ^β F(y) > m^β F(y).
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology MeasureTheory
variable {n : ℕ} {β ν c : ℝ} {H V : Upper n → ℝ}

private theorem stream_lower (h : Extension H V) (hc : 0 < c) {y : Space n}
    {m : ℝ} (hp : 0 < m) (hm : ∀ z, boundary V z ≤ m * (c + boundary H z))
    {t : ℝ} (ht : 0 < t) :
    (c + boundary H y) * Real.exp (-(m*t)) ≤ c + H (atHeight t y) := by
  let f := fun s : ℝ => (c + H (atHeight s y)) * Real.exp (m*s)
  let g := fun s : ℝ => -V (atHeight s y) * Real.exp (m*s) +
    (c + H (atHeight s y)) * (Real.exp (m*s) * m)
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f (g s) s := by
    simpa only [f,g,mul_one,Pi.mul_def] using! ((h.normal y s hs.1).const_add c).mul
      ((hasDerivAt_id' s).const_mul m).exp
  have hcont : ContinuousOn f (Icc 0 t) :=
    (continuousOn_const.add ((h.stream.vertical_continuous y).mono Icc_subset_Ici_self)).mul
      (by fun_prop)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g ht hcont hder
  have hcmp := h.scalar.le_of_trace_le (h.stream.smul m) (mul_nonneg hp.le hc.le)
    (fun z => (hm z).trans_eq (by
      change m * (c + boundary H z) = m * boundary H z + m * c
      ring)) (atHeight_mem hs.1.le y)
  rw [Pi.smul_apply,smul_eq_mul] at hcmp
  have hg : 0 ≤ g s := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_right hcmp (Real.exp_pos (m*s)).le]
  rw [he,sub_zero,le_div_iff₀ ht,zero_mul,sub_nonneg] at hg
  have hf0 : f 0 = c + boundary H y := by simp [f,boundary]
  rw [hf0] at hg
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact hg

/-- This comparison only needs an affine upper support. The scalar
may change sign. Positivity of the denominator is used at the contact. -/
theorem Extension.fractional_support (h : Extension H V)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) {y : Space n} {m : ℝ}
    (hp : 0 < m) (hm : ∀ z, boundary V z ≤ m * (c + boundary H z))
    (hy : 0 < c + boundary H y) (heq : m * (c + boundary H y) = boundary V y) :
    boundary V y * m^β < fractional β V y := by
  let A := c + boundary H y
  let F := boundary V y
  let B := fun t : ℝ => c + H (atHeight t y) - A * Real.exp (-(m*t))
  let D := fun t : ℝ => F * Real.exp (-(m*t)) - V (atHeight t y)
  have hA : 0 < A := hy
  have hF : m*A = F := heq
  have hB : ContinuousOn B (Ici 0) :=
    (continuousOn_const.add (h.stream.vertical_continuous y)).sub (by fun_prop)
  have hB0 : B 0 = 0 := by simp [B,A,boundary]
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ B t :=
    fun _ ht => sub_nonneg.mpr (stream_lower h hc hp hm ht)
  obtain ⟨K,hK⟩ := h.stream.bounded
  have hbig : ∀ t : ℝ, 0 < t → B t ≤ c + K := fun t ht =>
    (sub_le_self _ (mul_nonneg hA.le (Real.exp_pos _).le)).trans
      (add_le_add le_rfl ((le_abs_self _).trans (hK _ (atHeight_mem ht.le y))))
  have hlim : Tendsto B atTop (𝓝 c) := by
    have ht : Tendsto (fun t : ℝ => m*t) atTop atTop := tendsto_id.const_mul_atTop hp
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [Function.comp_def,mul_zero,add_zero,sub_zero] using
      ((tendsto_const_nhds (x := c)).add (h.stream.vertical_limit y)).sub
        ((tendsto_const_nhds (x := A)).mul he)
  have hd : ∀ t ∈ Ioi 0, HasDerivAt B (D t) t := by
    intro t ht
    have hx := ((h.normal y t ht).const_add c).sub
      ((((hasDerivAt_id' t).const_mul m).neg.exp).const_mul A)
    have he : -V (atHeight t y) - A * (Real.exp (-(m*t)) * -(m*1)) = D t := by
      unfold D
      rw [← hF]
      ring
    simp only [Pi.neg_apply,he] at hx
    exact hx
  have hD0 : D 0 = 0 := by simp [D,F,boundary]
  have hdD : DifferentiableWithinAt ℝ D (Ici 0) 0 :=
    DifferentiableWithinAt.sub (by fun_prop) (h.traceDeriv y)
  have hg := (symbol_integrable hb hu hp.le).integrable.const_mul F
  have he : (fun t => D t * t^(-(1+β))) =
      (fun t => integrand β V y t - F * symbolKernel β m t) := by
    funext t
    unfold D integrand F symbolKernel
    ring
  have hi : IntegrableOn (fun t => D t * t^(-(1+β))) (Ioi 0) := by
    rw [he]
    exact (h.integrable hb hu y).integrable.sub hg
  have hh := primitive_gain hb hu hc hB hB0 hpos hbig hlim hd hD0 hdD hi
  have he' (t : ℝ) : D t * t^(-(1+β)) = integrand β V y t - F * symbolKernel β m t :=
    congrFun he t
  simp_rw [he'] at hh
  rw [integral_sub (h.integrable hb hu y).integrable hg,integral_const_mul,sub_pos] at hh
  have hγ := div_pos hb (Real.Gamma_pos_of_pos (sub_pos.mpr hu))
  have hx := mul_lt_mul_of_pos_left hh hγ
  change F * m ^ β < _
  rw [mul_left_comm,fractional_symbol hb hu hp.le] at hx
  exact hx

/-- A strict lower bound with the precise multiplier normalization. -/
theorem Extension.fractional_gain (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) {y : Space n}
    (hp : 0 < ratio c H V y) (hm : ∀ z, ratio c H V z ≤ ratio c H V y) :
    boundary V y * (ratio c H V y)^β < fractional β V y :=
  h.fractional_support hb hu hc hp (fun z => (div_le_iff₀ (h.den_pos hf hc z)).mp (hm z))
    (h.den_pos hf hc y) (h.den_mul_ratio hf hc y)

theorem Extension.signed_gap (h : Extension H V) (hA : ∀ y, 0 < c + boundary H y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν) {y : Space n}
    (hp : 0 < ratio c H V y) (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y) :
    (1+c + ν * (ratio c H V y)^β) * ratio c H V y < normalized β ν c H V y := by
  apply (lt_div_iff₀ (hA y)).mpr
  have hd : radial (boundary V) y = ratio c H V y * radial (boundary H) y :=
    signed_contact_derivative hA hm hdF hdG y
  have he : ratio c H V y * (c + boundary H y) = boundary V y := div_mul_cancel₀ _ (hA y).ne'
  have hh : (c + boundary H y) * radial (boundary V) y -
      radial (boundary H) y * boundary V y = 0 := by
    rw [hd,← he]
    ring
  have hpos := mul_lt_mul_of_pos_left (h.fractional_support hb hu hc hp
    (fun z => (div_le_iff₀ (hA z)).mp (hm z)) (hA y) he) hn
  rw [residual, mul_assoc, he]
  linarith only [hpos,hh]

theorem Extension.nonlinear_gap (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν) {y : Space n}
    (hp : 0 < ratio c H V y) (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y) :
    (1+c + ν * (ratio c H V y)^β) * ratio c H V y < normalized β ν c H V y :=
  h.signed_gap (h.den_pos hf hc) hb hu hc hn hp hm hdF hdG

/-- A sign-changing subsolution with a positive value must have a point
where the total radial drift coefficient c+G is nonpositive. -/
theorem Extension.drift_obstruction (h : Extension H V)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : Differentiable ℝ (boundary H))
    (hp : ∃ y, 0 < boundary V y) (he : ∀ y, residual β ν c H V y ≤ 0) :
    ∃ y, c + boundary H y ≤ 0 := by
  by_contra! hA
  obtain ⟨y,hy,hm⟩ := h.signed_max hA hc hp
  have hx := h.signed_gap hA hb hu hc hn hy hm (hdF y) (hdG y)
  have ht := (mul_pos (show 0 < 1+c + ν * (ratio c H V y)^β by positivity) hy).trans hx
  exact ht.not_ge (div_nonpos_of_nonpos_of_nonneg (he y) (hA y).le)

end DSQG.Profile.Sheet
