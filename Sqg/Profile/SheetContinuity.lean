/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetDissipation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Continuity of the lifted dissipation at the axis

The quotient by xy in the planar equation cannot be evaluated at y = 0
by division. Local C¹ regularity of the extension at the origin suffices
to pass to the limit there.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology MeasureTheory Metric
variable {n : ℕ} {β : ℝ} {H V : Upper n → ℝ}

theorem upper_convex (n : ℕ) : Convex ℝ (upper n) := by
  intro x hx y hy a b ha hb _
  show 0 ≤ (a • x + b • y) 0
  simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
    add_nonneg (mul_nonneg ha (show 0 ≤ x 0 from hx)) (mul_nonneg hb (show 0 ≤ y 0 from hy))

theorem atHeight_sub (s t : ℝ) (y x : Space n) :
    atHeight s y - atHeight t x = atHeight (s-t) (y-x) := by
  ext i
  cases i using Fin.cases <;> simp

theorem dist_atHeight_zero (y x : Space n) :
    dist (atHeight 0 y) (atHeight 0 x) = dist y x := by
  rw [dist_eq_norm,atHeight_sub,sub_zero,norm_atHeight_zero,dist_eq_norm]

theorem dist_height {t : ℝ} (ht : 0 ≤ t) (y : Space n) :
    dist (atHeight t y) (atHeight 0 y) = t := by
  rw [dist_eq_norm,atHeight_sub,sub_zero,sub_self]
  have h : ‖atHeight t (0 : Space n)‖^2 = t^2 := by simp [norm_atHeight_sq]
  exact le_antisymm (le_of_sq_le_sq h.le ht) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem Poisson.horizontal_continuous (h : Poisson V) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y => V (atHeight t y)) :=
  continuousOn_univ.mp (h.continuous.comp (atHeight_continuous_right t).continuousOn
    (fun y _ => atHeight_mem ht y))

theorem Poisson.integrand_continuous (h : Poisson V) (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y => integrand β V y t) :=
  (h.boundary_continuous.sub (h.horizontal_continuous ht)).mul continuous_const

private lemma local_control {y₀ : Space n}
    (hs : ContDiffWithinAt ℝ 1 V (upper n) (atHeight 0 y₀)) :
    ∃ a K : ℝ, 0 < a ∧ ∀ y ∈ ball y₀ a, ∀ t ∈ Ioc (0 : ℝ) a,
      |slope (fun r => V (atHeight r y)) 0 t| ≤ K := by
  obtain ⟨K,s,hs',hK⟩ := hs.exists_lipschitzOnWith (upper_convex n)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs'
  refine ⟨δ/2,K,by positivity,fun y hy t ht => ?_⟩
  have hmem (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ δ/2) : atHeight r y ∈ s := by
    refine hsub ⟨?_,atHeight_mem hr y⟩
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle _ (atHeight 0 y) _)
    rw [dist_height hr,dist_atHeight_zero]
    linarith only [hr',mem_ball.mp hy]
  have hh := hK.dist_le_mul _ (hmem t ht.1.le ht.2) _ (hmem 0 le_rfl (by positivity))
  rw [Real.dist_eq,dist_height ht.1.le] at hh
  rw [slope_def_field,sub_zero,abs_div,abs_of_pos ht.1]
  exact (div_le_iff₀ ht.1).mpr hh

theorem Extension.fractional_continuousAt (h : Extension H V) (hb : 0 < β) (hu : β < 1)
    {y₀ : Space n} (hs : ContDiffWithinAt ℝ 1 V (upper n) (atHeight 0 y₀)) :
    ContinuousAt (fractional β V) y₀ := by
  obtain ⟨a,K,ha,hK⟩ := local_control hs
  have hsmall : ContinuousAt (fun y => ∫ t in Ioc (0 : ℝ) a, integrand β V y t) y₀ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 a) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith : -1 < -β)).1
    refine continuousAt_of_dominated (F := integrand β V)
      (Eventually.of_forall (fun y => ((h.integrable hb hu y).mono_set
        (show Ioc 0 a ⊆ Ioi 0 from fun _ ht => ht.1)).aestronglyMeasurable))
      ?_ (hi.integrable.const_mul K) ?_
    · filter_upwards [ball_mem_nhds y₀ ha] with y hy
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
      rw [Real.norm_eq_abs,integrand_slope V y ht.1,abs_mul,abs_neg,
        abs_of_nonneg (Real.rpow_nonneg ht.1.le (-β))]
      exact mul_le_mul_of_nonneg_right (hK y hy t ht) (Real.rpow_nonneg ht.1.le _)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun _ ht =>
        (h.scalar.integrand_continuous β ht.1.le).continuousAt)
  have hlarge : ContinuousAt (fun y => ∫ t in Ioi a, integrand β V y t) y₀ := by
    obtain ⟨B,hB⟩ := h.scalar.bounded
    have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1+β) < -1) ha
    refine continuousAt_of_dominated (F := integrand β V)
      (Eventually.of_forall (fun y =>
        ((h.integrable hb hu y).mono_set (Ioi_subset_Ioi ha.le)).aestronglyMeasurable))
      ?_ (hi.integrable.const_mul (B+B)) ?_
    · refine Eventually.of_forall (fun y => ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => ?_))
      have h0 := ha.trans ht
      rw [Real.norm_eq_abs,integrand,abs_mul,abs_of_nonneg (Real.rpow_nonneg h0.le _)]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add (hB _ (atHeight_mem le_rfl y)) (hB _ (atHeight_mem h0.le y))))
        (Real.rpow_nonneg h0.le _)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht =>
        (h.scalar.integrand_continuous β (ha.trans ht).le).continuousAt)
  refine continuousAt_const.mul ((hsmall.add hlarge).congr ?_)
  refine Eventually.of_forall (fun y => ?_)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  exact (setIntegral_union (show Disjoint (Ioc (0 : ℝ) a) (Ioi a) from
    disjoint_left.mpr (fun _ ht ht' => (not_lt.mpr ht.2) ht'))
    measurableSet_Ioi ((h.integrable hb hu y).mono_set (show Ioc 0 a ⊆ Ioi 0 from fun _ ht => ht.1))
    ((h.integrable hb hu y).mono_set (Ioi_subset_Ioi ha.le))).symm

end DSQG.Profile.Sheet
