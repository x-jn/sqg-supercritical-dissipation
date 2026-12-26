/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetPlanar

/-!
# Quantitative defect of a putative stationary sheet

The estimate on the physical residual holds strictly inside the quadrant
even if the maximum of the lifted ratio occurs on the axis. Its right
side only uses the maximum of the ratio and the profile's stream.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology
variable {n : ℕ} {H V : Upper n → ℝ} {β ν c : ℝ}

/-- This supremum is attained for every nonzero, nonnegative admissible trace. -/
def peak (c : ℝ) (H V : Upper n → ℝ) : ℝ := ⨆ z, ratio c H V z

def threshold (β ν c : ℝ) (H V : Upper n → ℝ) : ℝ :=
  (1+c + ν * (peak c H V)^β) * peak c H V

theorem Extension.threshold_pos (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) (hn : 0 < ν) (hp : ∃ y, 0 < boundary V y) (β : ℝ) :
    0 < threshold β ν c H V := by
  obtain ⟨y,hy,hm⟩ := h.positive_max hf hc hp
  have ht : 0 < peak c H V := hy.trans_eq
    (ciSup_eq_of_forall_le_of_forall_lt_exists_gt hm (fun _ hlt => ⟨y,hlt⟩)).symm
  unfold threshold
  positivity

theorem Extension.threshold_contact (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    {y : Space n} (hp : 0 < ratio c H V y) (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y) :
    threshold β ν c H V < normalized β ν c H V y := by
  rw [threshold,peak,ciSup_eq_of_forall_le_of_forall_lt_exists_gt hm (fun _ hlt => ⟨y,hlt⟩)]
  exact h.nonlinear_gap hf hb hu hc hn hp hm hdF hdG

theorem Extension.nonlinear_sup (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : Differentiable ℝ (boundary H))
    (hp : ∃ y, 0 < boundary V y) (hr : BddAbove (range (normalized β ν c H V))) :
    0 < threshold β ν c H V ∧ threshold β ν c H V < ⨆ z, normalized β ν c H V z := by
  obtain ⟨y,hy,hm⟩ := h.positive_max hf hc hp
  exact ⟨h.threshold_pos hf hc hn hp β,
    (h.threshold_contact hf hb hu hc hn hy hm (hdF y) (hdG y)).trans_le (le_ciSup hr y)⟩

variable {U : Upper 2 → ℝ} {H V : Upper 3 → ℝ}

theorem Extension.planar_threshold (h : Extension H V)
    (hf : ∀ y, 0 ≤ boundary V y) (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (hp : ∃ y, 0 < boundary V y) :
    ∃ y : ℝ, 0 < y ∧ y * (threshold β ν c H V * (c + boundary H (axis y))) <
      planeResidual β ν c H V 1 y := by
  let A := threshold β ν c H V
  let f := fun z => residual β ν c H V z - A * (c + boundary H z)
  obtain ⟨z,hz,hm⟩ := h.positive_max hf hc hp
  have he : ratio c H V z = ratio c H V (axis ‖z‖) := by
    rw [ratio,hr z,(h.symmetry hr).1.trace z]; rfl
  rw [he] at hz hm
  have hF := hdF.differentiable one_ne_zero
  have hG := hdG.differentiable one_ne_zero
  have hgap := h.threshold_contact hf hb hu hc hn hz hm (hF _) (hG _)
  have hpos : 0 < f (axis ‖z‖) := sub_pos.mpr ((lt_div_iff₀ (h.den_pos hf hc _)).mp hgap)
  suffices hh : ∃ y : ℝ, 0 < y ∧ 0 < f (axis y) by
    obtain ⟨y,hy,hy'⟩ := hh
    refine ⟨y,hy,?_⟩
    rw [planeResidual_eq hF hG,one_mul]
    exact mul_lt_mul_of_pos_left (sub_pos.mp hy') hy
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0] at hpos
    have hct : ContinuousAt f 0 :=
      (h.residual_continuous_origin hb hu hdF hdG hs ν c).sub
        (continuousAt_const.mul (continuousAt_const.add hdG.continuous.continuousAt))
    have hct' : ContinuousAt (fun r => f (axis r)) 0 :=
      (show ContinuousAt f (axis 0) by simpa using hct).comp axis_continuous.continuousAt
    have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < f (axis y) :=
      (hct'.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
    have hpos' : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
    exact (hpos'.and hev).exists
  · exact ⟨_,h0,hpos⟩

theorem Extension.physical_threshold (h : Extension H V) (hg : Physical U)
    (ht : trace U = plane V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (hp : ∃ y, 0 < boundary V y) :
    ∃ y : ℝ, 0 < y ∧ 0 < (β⁻¹*y + potential U 1 y) * threshold β ν β⁻¹ H V ∧
      (β⁻¹*y + potential U 1 y) * threshold β ν β⁻¹ H V < physicalResidual β ν β⁻¹ U 1 y := by
  have hc := inv_pos.mpr hb
  obtain ⟨y,hy,hh⟩ := h.planar_threshold hf hb hu hc hn hdF hdG hs hr hp
  refine ⟨y,hy,?_⟩
  have he : β⁻¹*y + potential U 1 y = y * (β⁻¹ + boundary H (axis y)) := by
    rw [(h.physical_potential hf (h.physical_unique hr hg ht) 1 y).2]
    change β⁻¹*y + 1*y*boundary H (axis y) = _
    ring
  rw [he,h.physical_residual hf hb hu hr hg ht]
  exact ⟨mul_pos (mul_pos hy (h.den_pos hf hc _)) (h.threshold_pos hf hc hn hp β),
    (by rw [mul_assoc,mul_comm (β⁻¹ + _)]; exact hh)⟩

end DSQG.Profile.Sheet
