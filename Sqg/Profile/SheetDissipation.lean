/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetPoisson
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fractional dissipation by a Poisson difference

For 0 < β < 1 use the semigroup normalization β / Γ(1-β). The derivative
at the lower endpoint gives an integrable t^(-β) bound. At infinity the
difference is bounded. At a positive ratio maximum the integral is strictly
positive since the extension decays along the vertical line.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology MeasureTheory
variable {n : ℕ} {β : ℝ} {H V : Upper n → ℝ}

def integrand (β : ℝ) (V : Upper n → ℝ) (y : Space n) (t : ℝ) : ℝ :=
  (boundary V y - V (atHeight t y)) * t ^ (-(1+β))

def fractional (β : ℝ) (V : Upper n → ℝ) (y : Space n) : ℝ :=
  (β / Real.Gamma (1-β)) * ∫ t in Ioi (0 : ℝ), integrand β V y t

theorem integrand_slope (V : Upper n → ℝ) (y : Space n) {t : ℝ} (ht : 0 < t) :
    integrand β V y t = -(slope (fun s => V (atHeight s y)) 0 t) * t ^ (-β) := by
  rw [integrand,boundary,slope_def_field,sub_zero,div_eq_mul_inv,
    show -(1+β) = -1 + -β by ring,Real.rpow_add ht,Real.rpow_neg_one]
  ring

theorem Poisson.continuous_integrand (hV : Poisson V) (β : ℝ) (y : Space n) :
    ContinuousOn (integrand β V y) (Ioi 0) :=
  (continuousOn_const.sub ((hV.vertical_continuous y).mono Ioi_subset_Ici_self)).mul
    (continuousOn_id.rpow_const (fun _ ht => .inl (ne_of_gt ht)))

theorem Extension.integrable (h : Extension H V) (hb : 0 < β) (hu : β < 1)
    (y : Space n) : IntegrableOn (integrand β V y) (Ioi 0) := by
  let v := fun t => V (atHeight t y)
  have hv : DifferentiableWithinAt ℝ v (Ici 0) 0 := h.traceDeriv y
  have hd := hv.hasDerivWithinAt.mono Ioi_subset_Ici_self
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hd
  let A := |derivWithin v (Ici 0) 0| + 1
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), |slope v 0 t| < A :=
    hs.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨a,ha,hbnd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have hc := h.scalar.continuous_integrand β y
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 a) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith : -1 < -β)).1
    refine Integrable.mono' (hi.integrable.const_mul A)
      ((hc.mono (show Ioc 0 a ⊆ Ioi (0 : ℝ) from fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    rw [Real.norm_eq_abs, integrand_slope V y ht.1,abs_mul,abs_neg,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le (-β))]
    exact mul_le_mul_of_nonneg_right (hbnd ht).le (Real.rpow_nonneg ht.1.le _)
  · obtain ⟨B,hB⟩ := h.scalar.bounded
    have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1+β) < -1) ha
    refine Integrable.mono' (hi.integrable.const_mul (|boundary V y| + B))
      ((hc.mono (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have h0 := ha.trans ht
    rw [Real.norm_eq_abs,integrand,abs_mul,abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add le_rfl (hB _ (atHeight_mem h0.le y))))
      (Real.rpow_nonneg h0.le _)

theorem Extension.fractional_pos (h : Extension H V) (hb : 0 < β) (hu : β < 1)
    {y : Space n} (hp : 0 < boundary V y)
    (hmax : ∀ t : ℝ, 0 < t → V (atHeight t y) ≤ boundary V y) :
    0 < fractional β V y := by
  apply mul_pos (div_pos hb (Real.Gamma_pos_of_pos (sub_pos.mpr hu)))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] integrand β V y :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
      mul_nonneg (sub_nonneg.mpr (hmax t ht)) (Real.rpow_nonneg (le_of_lt ht) _))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (h.integrable hb hu y)).mpr
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((h.scalar.vertical_limit y).eventually (gt_mem_nhds hp))
  have hvol : 0 < volume (Ioi (max 0 R)) := isOpen_Ioi.measure_pos volume nonempty_Ioi
  refine hvol.trans_le (measure_mono ?_)
  intro t ht
  obtain ⟨ht0,htR⟩ := max_lt_iff.mp (show max 0 R < t from ht)
  have hx : 0 < integrand β V y t :=
    mul_pos (sub_pos.mpr (hR t htR.le)) (Real.rpow_pos_of_pos ht0 _)
  exact ⟨hx.ne',ht0⟩

end DSQG.Profile.Sheet
