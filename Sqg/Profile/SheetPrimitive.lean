/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetSymbol
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weighted comparison from an ordered primitive

Suppose B vanishes to second order at zero, is nonnegative and bounded,
and tends to a strictly positive limit at infinity. Integrating its
derivative against t^(-1-β) then gives a strictly positive number.
The vanishing estimate below only needs a right derivative of B' at zero.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology MeasureTheory

variable {β c C : ℝ} {B D : ℝ → ℝ}

private theorem quadratic_bound (hc : ContinuousOn B (Ici 0)) (hB : B 0 = 0)
    (hd : ∀ t ∈ Ioi 0, HasDerivAt B (D t) t)
    (hD : D 0 = 0) (hdD : DifferentiableWithinAt ℝ D (Ici 0) 0) :
    ∃ a M : ℝ, 0 < a ∧ ∀ t ∈ Ioc (0 : ℝ) a, B t ≤ M*t^2 := by
  have h₁ := hdD.hasDerivWithinAt.mono Ioi_subset_Ici_self
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp h₁
  let M := |derivWithin D (Ici 0) 0|+1
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), |slope D 0 t| < M :=
    h₂.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨a,ha,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  refine ⟨a,M,ha,fun t ht => ?_⟩
  obtain ⟨s,hst,he⟩ := exists_hasDerivAt_eq_slope B D ht.1
    (hc.mono Icc_subset_Ici_self) (fun _ hu => hd _ hu.1)
  have hle : slope D 0 s ≤ M :=
    (le_abs_self _).trans (hbound ⟨hst.1,hst.2.le.trans ht.2⟩).le
  rw [slope_def_field,sub_zero,hD,sub_zero,div_le_iff₀ hst.1,he,sub_zero,hB,sub_zero,
    div_le_iff₀ ht.1] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst.2.le hm) ht.1.le).trans_eq (by ring))

private theorem power_two_mul {t : ℝ} (ht : 0 < t) (r : ℝ) :
    t^2 * t^r = t^((2 : ℝ)+r) := by
  rw [Real.rpow_add ht]
  norm_num

private theorem upper_zero (hu : β < 1) (hpos : ∀ t : ℝ, 0 < t → 0 ≤ B t)
    {a M : ℝ} (ha : 0 < a) (hbound : ∀ t ∈ Ioc (0 : ℝ) a, B t ≤ M*t^2) :
    Tendsto (fun t => B t * t^(-(1+β))) (𝓝[>] 0) (𝓝 0) := by
  have hp := sub_pos.mpr hu
  have hc : Continuous (fun t : ℝ => M * t^(1-β)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => .inr hp.le))
  have ht : Tendsto (fun t : ℝ => M * t^(1-β)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero] using
      ((hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t h
    exact mul_nonneg (hpos t h) (Real.rpow_nonneg (le_of_lt h) _)
  · filter_upwards [Ioo_mem_nhdsGT ha] with t h
    refine (mul_le_mul_of_nonneg_right (hbound t ⟨h.1,h.2.le⟩)
      (Real.rpow_nonneg h.1.le _)).trans_eq ?_
    rw [mul_assoc,power_two_mul h.1,show (2:ℝ) + -(1+β) = 1-β by ring]

private theorem primitive_integrable (hb : 0 < β) (hu : β < 1)
    (hc : ContinuousOn B (Ici 0)) (hpos : ∀ t : ℝ, 0 < t → 0 ≤ B t)
    (hbig : ∀ t : ℝ, 0 < t → B t ≤ C) {a M : ℝ} (ha : 0 < a)
    (hbound : ∀ t ∈ Ioc (0 : ℝ) a, B t ≤ M*t^2) :
    IntegrableOn (fun t => B t * t^(-(1+β)-1)) (Ioi 0) := by
  have hc' : ContinuousOn (fun t => B t * t^(-(1+β)-1)) (Ioi 0) :=
    (hc.mono Ioi_subset_Ici_self).mul
      (continuousOn_id.rpow_const (fun _ ht => .inl (ne_of_gt ht)))
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 a) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith : -1 < -β)).1
    refine Integrable.mono' (hi.integrable.const_mul M)
      ((hc'.mono (show Ioc 0 a ⊆ Ioi (0 : ℝ) from fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    have hp := Real.rpow_nonneg ht.1.le (-(1+β)-1)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpos _ ht.1) hp)]
    refine (mul_le_mul_of_nonneg_right (hbound t ht) hp).trans_eq ?_
    rw [mul_assoc,power_two_mul ht.1,show (2:ℝ) + (-(1+β)-1) = -β by ring]
  · have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1+β)-1 < -1) ha
    refine Integrable.mono' (hi.integrable.const_mul C)
      ((hc'.mono (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have hp := Real.rpow_nonneg (ha.trans ht).le (-(1+β)-1)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpos _ (ha.trans ht)) hp)]
    exact mul_le_mul_of_nonneg_right (hbig t (ha.trans ht)) hp

theorem primitive_gain (hb : 0 < β) (hu : β < 1) (hc : 0 < c)
    (hcont : ContinuousOn B (Ici 0)) (hB : B 0 = 0) (hpos : ∀ t : ℝ, 0 < t → 0 ≤ B t)
    (hbig : ∀ t : ℝ, 0 < t → B t ≤ C) (hlim : Tendsto B atTop (𝓝 c))
    (hd : ∀ t ∈ Ioi 0, HasDerivAt B (D t) t)
    (hD : D 0 = 0) (hdD : DifferentiableWithinAt ℝ D (Ici 0) 0)
    (hi : IntegrableOn (fun t => D t * t^(-(1+β))) (Ioi 0)) :
    0 < ∫ t in Ioi (0 : ℝ), D t * t^(-(1+β)) := by
  obtain ⟨a,M,ha,hbound⟩ := quadratic_bound hcont hB hd hD hdD
  have hiB := primitive_integrable hb hu hcont hpos hbig ha hbound
  have hpB : 0 < ∫ t in Ioi (0 : ℝ), B t * t^(-(1+β)-1) := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => B t * t^(-(1+β)-1)) :=
      ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
        mul_nonneg (hpos t ht) (Real.rpow_nonneg (le_of_lt ht) _))
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hiB).mpr
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hc))
    have hvol : 0 < volume (Ioi (max 0 R)) := isOpen_Ioi.measure_pos volume nonempty_Ioi
    refine hvol.trans_le (measure_mono ?_)
    intro t ht
    obtain ⟨ht0,htR⟩ := max_lt_iff.mp (show max 0 R < t from ht)
    exact ⟨(mul_pos (hR t htR.le) (Real.rpow_pos_of_pos ht0 _)).ne',ht0⟩
  let w := fun t : ℝ => t^(-(1+β))
  let dw := fun t : ℝ => -(1+β) * t^(-(1+β)-1)
  have hw (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt w (dw t) t :=
    Real.hasDerivAt_rpow_const (.inl (ne_of_gt ht))
  have de (t : ℝ) : B t * dw t = -(1+β) * (B t * t^(-(1+β)-1)) := by
    unfold dw
    ring
  have hin : IntegrableOn (B * dw) (Ioi 0) := by
    rw [Pi.mul_def]
    simp_rw [de]
    exact hiB.integrable.const_mul _
  have ht : Tendsto (B*w) atTop (𝓝 0) := by
    simpa only [w,Pi.mul_def,mul_zero] using
      hlim.mul (tendsto_rpow_neg_atTop (show 0 < 1+β by positivity))
  have he := integral_Ioi_mul_deriv_eq_deriv_mul hd hw hin hi (upper_zero hu hpos ha hbound) ht
  simp_rw [de,integral_const_mul,w] at he
  linarith only [he,mul_pos (show 0 < 1+β by positivity) hpB]

end DSQG.Profile.Sheet
