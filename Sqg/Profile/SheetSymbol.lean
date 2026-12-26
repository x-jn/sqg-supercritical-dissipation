/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetDissipation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-!
# Poisson normalization

Integration along a vertical line recovers the inverse-order-one stream.
On a mode of frequency modulus r the vertical Poisson factor is exp(-rt).
We calculate its exact fractional multiplier, including r = 0. No Fourier
transform of an unbounded affine function is taken.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology MeasureTheory
variable {n : ℕ} {β r : ℝ} {H V : Upper n → ℝ}

theorem Extension.stream_integral (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (y : Space n) : IntegrableOn (fun t => V (atHeight t y)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), V (atHeight t y)) = boundary H y := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => H (atHeight s y)) (-V (atHeight t y)) t :=
    h.normal y
  have hn : ∀ t ∈ Ioi (0 : ℝ), -V (atHeight t y) ≤ 0 :=
    fun t ht => neg_nonpos.mpr (h.scalar.nonnegative hf (atHeight_mem (le_of_lt ht) y))
  have hi := integrableOn_Ioi_deriv_of_nonpos
    (g' := fun t => -V (atHeight t y)) (h.stream.vertical_continuous y 0 le_rfl)
    hd hn (h.stream.vertical_limit y)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto (f' := fun t => -V (atHeight t y))
    (h.stream.vertical_continuous y 0 le_rfl) hd hi (h.stream.vertical_limit y)
  rw [integral_neg,zero_sub,neg_inj] at he
  exact ⟨integrable_neg_iff.mp hi,he⟩

def symbolKernel (β r t : ℝ) := (1-Real.exp (-(r*t))) * t ^ (-(1+β))

private lemma exp_diff (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1-Real.exp (-(r*t)) ∧ 1-Real.exp (-(r*t)) ≤ r*t := by
  have hp := mul_nonneg hr ht
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  · linarith only [Real.add_one_le_exp (-(r*t))]

theorem symbol_integrable (hb : 0 < β) (hu : β < 1) (hr : 0 ≤ r) :
    IntegrableOn (symbolKernel β r) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (symbolKernel β r) (Ioi (0 : ℝ)) := by
    unfold symbolKernel
    apply ContinuousOn.mul
    · fun_prop
    · exact continuousOn_id.rpow_const (fun _ ht => .inl (ne_of_gt ht))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < -β)).1
    refine Integrable.mono' (hi.integrable.const_mul r)
      ((hc.mono (show Ioc 0 1 ⊆ Ioi (0 : ℝ) from fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    have hg := exp_diff hr ht.1.le
    have hn := Real.rpow_nonneg ht.1.le (-(1+β))
    rw [Real.norm_eq_abs,symbolKernel,abs_of_nonneg (mul_nonneg hg.1 hn)]
    refine (mul_le_mul_of_nonneg_right hg.2 hn).trans_eq ?_
    rw [mul_assoc,show -(1+β) = -β - 1 by ring,Real.rpow_sub_one ht.1.ne']
    field_simp [ht.1.ne']
  · have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1+β) < -1) one_pos
    refine Integrable.mono' hi.integrable
      ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht' := zero_le_one.trans (le_of_lt ht)
    have hg := exp_diff hr ht'
    have hn := Real.rpow_nonneg ht' (-(1+β))
    rw [Real.norm_eq_abs,symbolKernel,abs_of_nonneg (mul_nonneg hg.1 hn)]
    exact mul_le_of_le_one_left hn (sub_le_self _ (Real.exp_pos _).le)

private lemma zero_limit (hu : β < 1) (hr : 0 < r) :
    Tendsto (fun t : ℝ => (1-Real.exp (-(r*t))) * t^(-β)) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < 1-β := sub_pos.mpr hu
  have ht : Tendsto (fun t : ℝ => r * t^(1-β)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => r * t^(1-β)) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => .inr hb.le))
    simpa only [Real.zero_rpow hb.ne',mul_zero] using
      ((hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t h
    have ht0 : 0 ≤ t := le_of_lt h
    exact mul_nonneg (exp_diff hr.le ht0).1 (Real.rpow_nonneg ht0 _)
  · filter_upwards [self_mem_nhdsWithin] with t h
    have ht0 : 0 < t := h
    refine (mul_le_mul_of_nonneg_right (exp_diff hr.le ht0.le).2
      (Real.rpow_nonneg ht0.le _)).trans_eq ?_
    rw [sub_eq_add_neg,Real.rpow_add ht0,Real.rpow_one,mul_assoc]

private lemma far_limit (hb : 0 < β) (hr : 0 < r) :
    Tendsto (fun t : ℝ => (1-Real.exp (-(r*t))) * t^(-β)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => r*t) atTop atTop := tendsto_id.const_mul_atTop hr
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  simpa only [Function.comp_def,mul_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub he).mul (tendsto_rpow_neg_atTop hb)

/-- The positive normalization in `fractional` gives exactly r^β. -/
theorem fractional_symbol (hb : 0 < β) (hu : β < 1) (hr : 0 ≤ r) :
    β / Real.Gamma (1-β) * (∫ t in Ioi (0 : ℝ), symbolKernel β r t) = r^β := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [symbolKernel,Real.zero_rpow hb.ne']
  have hb' := sub_pos.mpr hu
  have hΓ := Real.Gamma_pos_of_pos hb'
  let f := fun t : ℝ => 1-Real.exp (-(r*t))
  let g := fun t : ℝ => t^(-β)
  let df := fun t : ℝ => r * Real.exp (-(r*t))
  let dg := fun t : ℝ => -β * t^(-(1+β))
  have hf (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivAt f (df t) t := by
    simpa [f,df,mul_comm] using ((((hasDerivAt_id' t).const_mul r).neg.exp).const_sub 1)
  have hg (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt g (dg t) t := by
    simpa only [g,dg,show -β-1 = -(1+β) by ring] using
      (Real.hasDerivAt_rpow_const (p := -β) (x := t) (.inl (ne_of_gt ht)))
  let j := fun t : ℝ => t^(-β) * Real.exp (-(r*t))
  have he : (∫ t in Ioi (0 : ℝ), j t) = (1/r)^(1-β) * Real.Gamma (1-β) := by
    simpa only [j,show 1-β-1 = -β by ring] using Real.integral_rpow_mul_exp_neg_mul_Ioi hb' hr
  have hj : IntegrableOn j (Ioi 0) := by
    by_contra hn
    have hp : 0 < ∫ t in Ioi (0 : ℝ), j t := by rw [he]; positivity
    exact hp.ne' (integral_undef hn)
  have h1 (t : ℝ) : f t * dg t = -β * symbolKernel β r t := by
    unfold f dg symbolKernel
    ring
  have h2 (t : ℝ) : df t * g t = r * j t := by unfold df g j; ring
  have hi : IntegrableOn (f * dg) (Ioi 0) := by
    rw [Pi.mul_def]
    simp_rw [h1]
    exact (symbol_integrable hb hu hr.le).integrable.const_mul _
  have hi' : IntegrableOn (df * g) (Ioi 0) := by
    rw [Pi.mul_def]
    simp_rw [h2]
    exact hj.integrable.const_mul _
  have hx := integral_Ioi_mul_deriv_eq_deriv_mul hf hg hi hi'
    (zero_limit hu hr) (far_limit hb hr)
  simp_rw [h1,h2,integral_const_mul,he] at hx
  have hr' : r*(1/r)^(1-β) = r^β := by
    rw [one_div,← Real.rpow_neg_eq_inv_rpow]
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr,show 1 + -(1-β) = β by ring]
  rw [div_mul_eq_mul_div,div_eq_iff hΓ.ne']
  linarith only [hx,congrArg (fun z => z * Real.Gamma (1-β)) hr']

end DSQG.Profile.Sheet
