/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetDefect
public import Sqg.Profile.SheetGain
public import Sqg.Profile.SheetSample
public import Sqg.Profile.SheetDynamic
public import Sqg.Profile.SheetSplit

/-!
# Exclusion of nonnegative lifted affine profiles

The scalar and stream on the plane are x y F(y e₁) and x y G(y e₁),
respectively, with decaying, normalized extensions in four dimensions.
Only F is assumed radial and nonnegative. The exclusion concerns this
specified extension class, without a gluing or stability assertion.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set InnerProductSpace

theorem zero_extension (n : ℕ) : Extension (0 : Upper n → ℝ) 0 := by
  have hp : Poisson (0 : Upper n → ℝ) := by
    refine ⟨continuousOn_const,fun _ _ => harmonicAt_const 0,fun δ hδ => ?_⟩
    exact ⟨1,one_pos,fun _ _ _ => by simpa using hδ⟩
  exact ⟨hp,hp,fun _ t _ => by simpa using hasDerivAt_const (𝕜 := ℝ) t (0 : ℝ),
    fun _ => differentiableWithinAt_const 0⟩

variable {β ν : ℝ} {H V : Upper 3 → ℝ}

/-- Classical harmonicity on the physical half-space, including both
symmetry axes. The stream normal derivative is `Extension.plane_normal`. -/
theorem Extension.harmonic_planes (h : Extension H V) (hr : RadialTrace (boundary V)) :
    ContinuousOn (planeExtension H) (upper 2) ∧ ContinuousOn (planeExtension V) (upper 2) ∧
      HarmonicOnNhd (planeExtension H) (interiorHalf 2) ∧
      HarmonicOnNhd (planeExtension V) (interiorHalf 2) := by
  obtain ⟨hg,hf⟩ := h.symmetry hr
  exact ⟨Shift.continuous h.stream,Shift.continuous h.scalar,
    Shift.harmonic hg h.stream,Shift.harmonic hf h.scalar⟩

/-- In the nonzero case the physical planar equation fails at a point
strictly inside the first quadrant. -/
theorem Extension.positive_defect (h : Extension H V)
    (hf : ∀ y, 0 ≤ boundary V y) (hb : 0 < β) (hu : β < 1) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (hp : ∃ y, 0 < boundary V y) :
    ∃ y : ℝ, 0 < y ∧ 0 < planeResidual β ν β⁻¹ H V 1 y :=
  h.positive_plane_residual hf hb hu (inv_pos.mpr hb) hn hdF hdG hs hr (h.symmetry hr).1.trace hp

theorem affine_sheet_exclusion (h : Extension H V)
    (hf : ∀ y, 0 ≤ boundary V y) (hb : 0 < β) (hu : β < 1) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (he : ∀ x y, planeResidual β ν β⁻¹ H V x y = 0) :
    EqOn H 0 (upper 3) ∧ EqOn V 0 (upper 3) ∧ ∀ x y, plane V x y = 0 := by
  obtain ⟨hz,hp⟩ := h.no_plane_profile hf hb hu hn hdF hdG hs hr (h.symmetry hr).1.trace he
  obtain ⟨hH,hV⟩ := h.unique (zero_extension 3) hz
  exact ⟨hH,hV,hp⟩

/-- If F is positive anywhere, a stationary signed sheet necessarily
has a negative radial drift coefficient at some nonnegative radius. -/
theorem Extension.planar_drift_obstruction (h : Extension H V)
    (hb : 0 < β) (hu : β < 1) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (hp : ∃ y, 0 < boundary V y)
    (he : ∀ x y, planeResidual β ν β⁻¹ H V x y = 0) :
    ∃ y : ℝ, 0 ≤ y ∧ β⁻¹ + boundary H (axis y) < 0 := by
  by_contra! hA
  have hrG := (h.symmetry hr).1.trace
  have hpos (z : Space 3) : 0 ≤ β⁻¹ + boundary H z := by
    rw [hrG z]
    exact hA _ (norm_nonneg z)
  obtain ⟨y,_,hy⟩ := h.signed_plane_residual hpos hb hu (inv_pos.mpr hb) hn
    hdF hdG hs hr hrG hp
  exact hy.ne' (he _ _)

/-- The scalar Poisson extension is specified entirely in the physical
half-space. The lift is a condition on its boundary trace. -/
theorem physical_sheet_exclusion {U : Upper 2 → ℝ} (hg : Physical U)
    (h : Extension H V) (ht : trace U = plane V)
    (hf : ∀ y, 0 ≤ boundary V y) (hb : 0 < β) (hu : β < 1) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (he : ∀ x y, physicalResidual β ν β⁻¹ U x y = 0) :
    EqOn U 0 (upper 2) ∧ trace U = 0 ∧ potential U = 0 := by
  rw [h.physical_residual hf hb hu hr hg ht] at he
  obtain ⟨hH,hV,hp⟩ := affine_sheet_exclusion h hf hb hu hn hdF hdG hs hr he
  have heq := h.physical_unique hr hg ht
  refine ⟨?_,ht.trans (funext (fun x => funext (hp x))),?_⟩
  · intro z hz
    rw [heq hz,planeExtension,planeAt,hV (atHeight_mem hz _)]
    simp
  · funext x y
    rw [(h.physical_potential hf heq x y).2,plane,planeAt,hH (atHeight_mem le_rfl _)]
    simp

/-- Explicit smooth, strictly positive lifted scalar in the domain of
the estimate. Its planar profile is 2xy/(1+y²)². -/
theorem sample_defect (hb : 0 < β) (hu : β < 1) (hn : 0 < ν) :
    (∀ x y, plane Sample.V x y = 2*x*y/(1+y^2)^2) ∧
      ∃ y : ℝ, 0 < y ∧ 0 < planeResidual β ν β⁻¹ Sample.H Sample.V 1 y := by
  constructor
  · intro x y
    change x*y*boundary Sample.V (axis y) = _
    rw [Sample.boundary_V,norm_axis,sq_abs,div_eq_mul_inv,inv_pow]
    ring
  · exact Sample.extension.positive_defect (fun y => (Sample.positive y).le)
      hb hu hn Sample.C1_V Sample.C1_H Sample.C1_at_origin
      (fun z => by simp [Sample.boundary_V]) ⟨0,Sample.positive 0⟩

end DSQG.Profile.Sheet
