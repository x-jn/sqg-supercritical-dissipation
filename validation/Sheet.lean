/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg.Profile.Sheet

open DSQG.Profile.Sheet Set InnerProductSpace

example {H V : Upper 3 → ℝ} (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (ν : ℝ) (hn : 0 < ν) (hdF : Differentiable ℝ (boundary V))
    (hdG : Differentiable ℝ (boundary H)) (hp : ∃ y, 0 < boundary V y) :
    ∃ y, ratio (4/3) H V y = (⨆ z, ratio (4/3) H V z) ∧
      0 < (1+4/3) * ratio (4/3) H V y ∧
      (1+4/3) * ratio (4/3) H V y < normalized (3/4) ν (4/3) H V y :=
  h.max_residual hf (by norm_num) (by norm_num) (by norm_num) hn hdF hdG hp

example {H V : Upper 3 → ℝ} (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (ν : ℝ) (hn : 0 < ν) (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V)) (he : ∀ x y, planeResidual (3/4) ν (4/3) H V x y = 0) :
    EqOn H 0 (upper 3) ∧ EqOn V 0 (upper 3) ∧ ∀ x y, plane V x y = 0 :=
  affine_sheet_exclusion h hf (β := 3/4) (by norm_num) (by norm_num) hn hdF hdG hs hr
    (by simpa only [show ((3:ℝ)/4)⁻¹ = 4/3 by norm_num] using he)

example {ν : ℝ} (hn : 0 < ν) :
    ∃ y : ℝ, 0 < y ∧ 0 < planeResidual (3/4) ν (4/3) Sample.H Sample.V 1 y := by
  simpa only [show ((3:ℝ)/4)⁻¹ = 4/3 by norm_num] using
    (sample_defect (β := 3/4) (by norm_num) (by norm_num) hn).2

example {r : ℝ} (hr : 0 ≤ r) :
    ((3:ℝ)/4) / Real.Gamma (1-3/4) * (∫ t in Ioi (0 : ℝ), symbolKernel (3/4) r t) =
      r^((3:ℝ)/4) :=
  fractional_symbol (β := 3/4) (by norm_num) (by norm_num) hr

example : Extension (0 : Upper 3 → ℝ) 0 := zero_extension 3

#print axioms DSQG.Profile.Sheet.Poisson.bound
#print axioms DSQG.Profile.Sheet.Extension.unique
#print axioms DSQG.Profile.Sheet.Extension.stream_integral
#print axioms DSQG.Profile.Sheet.Extension.integrable
#print axioms DSQG.Profile.Sheet.Extension.integrable_plane
#print axioms DSQG.Profile.Sheet.Extension.vertical_comparison
#print axioms DSQG.Profile.Sheet.Extension.fractional_at_contact
#print axioms DSQG.Profile.Sheet.Extension.fractional_continuousAt
#print axioms DSQG.Profile.Sheet.Extension.max_residual
#print axioms DSQG.Profile.Sheet.Extension.sup_residual
#print axioms DSQG.Profile.Sheet.Extension.zero_of_residual_nonpos
#print axioms DSQG.Profile.Sheet.fractional_symbol
#print axioms DSQG.Profile.Sheet.planeResidual_eq
#print axioms DSQG.Profile.Sheet.Extension.plane_normal
#print axioms DSQG.Profile.Sheet.Extension.symmetry
#print axioms DSQG.Profile.Sheet.Extension.harmonic_planes
#print axioms DSQG.Profile.Sheet.Extension.positive_defect
#print axioms DSQG.Profile.Sheet.affine_sheet_exclusion
#print axioms DSQG.Profile.Sheet.Sample.extension
#print axioms DSQG.Profile.Sheet.sample_defect
#print axioms DSQG.Profile.Sheet.Slab.decay_of_stream
#print axioms DSQG.Profile.Sheet.Slab.return_obstruction
#print axioms DSQG.Profile.Sheet.Extension.split_gap
#print axioms DSQG.Profile.Sheet.Extension.split_slope

example {H V : Upper 3 → ℝ} (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    {y : Space 3} (hp : 0 < ratio (4/3) H V y)
    (hm : ∀ z, ratio (4/3) H V z ≤ ratio (4/3) H V y) :
    boundary V y * (ratio (4/3) H V y)^((3:ℝ)/4) < fractional (3/4) V y :=
  h.fractional_gain hf (by norm_num) (by norm_num) (by norm_num) hp hm

#print axioms DSQG.Profile.Sheet.primitive_gain
#print axioms DSQG.Profile.Sheet.Extension.fractional_gain
#print axioms DSQG.Profile.Sheet.Extension.nonlinear_gap
#print axioms DSQG.Profile.Sheet.Extension.fractional_support
#print axioms DSQG.Profile.Sheet.Extension.signed_gap
#print axioms DSQG.Profile.Sheet.Extension.drift_obstruction
#print axioms DSQG.Profile.Sheet.Extension.split_nonlinear_gap
#print axioms DSQG.Profile.Sheet.Extension.split_nonlinear_slope
#print axioms DSQG.Profile.Sheet.Slab.nonlinear_contact
#print axioms DSQG.Profile.Sheet.Extension.signed_plane_residual
#print axioms DSQG.Profile.Sheet.Extension.planar_drift_obstruction
#print axioms DSQG.Profile.Sheet.Extension.shifted_gap
#print axioms DSQG.Profile.Sheet.Extension.negative_drift
#print axioms DSQG.Profile.Sheet.compact_bound
#print axioms DSQG.Profile.Sheet.Physical.unique
#print axioms DSQG.Profile.Sheet.Poisson.physical
#print axioms DSQG.Profile.Sheet.Extension.physical_unique
#print axioms DSQG.Profile.Sheet.Extension.physical_potential
#print axioms DSQG.Profile.Sheet.Extension.physical_dissipation
#print axioms DSQG.Profile.Sheet.Extension.physical_residual
#print axioms DSQG.Profile.Sheet.physical_sheet_exclusion

example {H V : Upper 3 → ℝ} {U : Upper 2 → ℝ}
    (hg : Physical U) (h : Extension H V) (ht : DSQG.Profile.Sheet.trace U = plane V)
    (hf : ∀ y, 0 ≤ boundary V y) {ν : ℝ} (hn : 0 < ν)
    (hdF : ContDiff ℝ 1 (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hs : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0))
    (hr : RadialTrace (boundary V))
    (he : ∀ x y, physicalResidual (3/4) ν (4/3) U x y = 0) :
    EqOn U 0 (upper 2) ∧ DSQG.Profile.Sheet.trace U = 0 ∧ potential U = 0 :=
  physical_sheet_exclusion hg h ht hf (β := 3/4) (by norm_num) (by norm_num) hn
    hdF hdG hs hr (by simpa only [show ((3:ℝ)/4)⁻¹ = 4/3 by norm_num] using he)

example : Physical (planeExtension Sample.V) :=
  Sample.extension.scalar.physical
    (Sample.extension.symmetry (fun z => by simp [Sample.boundary_V])).2
#print axioms DSQG.Profile.Sheet.Extension.threshold_pos
#print axioms DSQG.Profile.Sheet.Extension.threshold_contact
#print axioms DSQG.Profile.Sheet.Extension.nonlinear_sup
#print axioms DSQG.Profile.Sheet.Extension.planar_threshold
#print axioms DSQG.Profile.Sheet.Extension.physical_threshold

example {ν : ℝ} (hn : 0 < ν) :
    ∃ y : ℝ, 0 < y ∧
      0 < ((4/3)*y + potential (planeExtension Sample.V) 1 y) *
        threshold (3/4) ν (4/3) Sample.H Sample.V ∧
      ((4/3)*y + potential (planeExtension Sample.V) 1 y) *
        threshold (3/4) ν (4/3) Sample.H Sample.V <
          physicalResidual (3/4) ν (4/3) (planeExtension Sample.V) 1 y := by
  have hr : RadialTrace (boundary Sample.V) := fun z => by simp [Sample.boundary_V]
  have hu := Sample.extension.scalar.physical (Sample.extension.symmetry hr).2
  simpa only [show ((3:ℝ)/4)⁻¹ = 4/3 by norm_num] using
    Sample.extension.physical_threshold hu rfl (fun y => (Sample.positive y).le)
      (β := 3/4) (by norm_num) (by norm_num) hn Sample.C1_V Sample.C1_H
      Sample.C1_at_origin hr ⟨0,Sample.positive 0⟩

example {H V : ℝ → Upper 3 → ℝ} {ν T : ℝ} (hT : 0 < T) (hn : 0 < ν)
    (h : Slab (3/4) ν (4/3) 0 T H V)
    (hf : boundary (V 0) = boundary (V T)) (hg : boundary (H 0) = boundary (H T))
    (hp : ∃ x, 0 < boundary (V T) x) :
    ∃ s ∈ Ioc (0:ℝ) T, ∃ y, (∀ r ∈ Icc (0:ℝ) T, ∀ z,
      ratio (4/3) (H r) (V r) z ≤ ratio (4/3) (H s) (V s) y) ∧
      deriv (fun r => boundary (H r) y) s < -(1+4/3) * (4/3 + boundary (H s) y) :=
  h.return_obstruction hT (by norm_num) (by norm_num) (by norm_num) hn hf hg hp
