/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs

/-! # First contact of a finite family of moments with individual thresholds -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder

/-- The first contact belongs to the observation interval. At that time
all monitored moments still satisfy their non-strict bounds, including
any others that meet their levels simultaneously. -/
theorem contact (p : Frame) {B : Barrier} {u v : ℝ} {m : ℕ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ p.top)
    (hinit : ∀ i ∈ Icc m p.J, p.h i u < B i)
    (hit : ∃ z ∈ Icc u v, ∃ i ∈ Icc m p.J, B i ≤ p.h i z) :
    ∃ w ∈ Ioc u v, (∀ z ∈ Icc u w, held p B m z) ∧
      ∃ i ∈ Icc m p.J, p.h i w = B i := by
  obtain ⟨z,hz,i,hi,hzi⟩ := hit
  rcases huv.eq_or_lt with rfl | _
  · have he := le_antisymm hz.2 hz.1
    exact ((hinit i hi).not_ge (he ▸ hzi)).elim
  have hc (j : ℕ) : ContinuousOn (p.h j) (Icc u v) :=
    (p.h_cont j).mono (Icc_subset_Icc hu hv)
  let E (j : ℕ) := {s | s ∈ Icc u v ∧ B j ≤ p.h j s}
  have hk (j : ℕ) : IsCompact (E j) := by
    have hclosed : IsClosed (E j) := isClosed_Icc.isClosed_le continuousOn_const (hc j)
    exact isCompact_Icc.of_isClosed_subset hclosed (fun _ hs => hs.1)
  have hcompact : IsCompact (⋃ j ∈ Icc m p.J, E j) :=
    (finite_Icc m p.J).isCompact_biUnion (fun j _ => hk j)
  obtain ⟨w,hw,hmin⟩ := hcompact.exists_isLeast ⟨z,mem_iUnion₂.mpr ⟨i,hi,hz,hzi⟩⟩
  obtain ⟨j,hj,hwv,hwj⟩ := mem_iUnion₂.mp hw
  have huw : u < w := hwv.1.lt_of_ne (fun he => (hinit j hj).not_ge (he.symm ▸ hwj))
  have hbound (s : ℝ) (hs : s ∈ Icc u w) : held p B m s := by
    intro k hkm
    by_contra! hgt
    have hsv := hs.2.trans hwv.2
    obtain ⟨r,hr,hrk⟩ := intermediate_value_Ioo hs.1
      ((hc k).mono (Icc_subset_Icc_right hsv))
      (show B k ∈ Ioo (p.h k u) (p.h k s) from ⟨hinit k hkm,hgt⟩)
    have hwr : w ≤ r :=
      hmin (mem_iUnion₂.mpr ⟨k,hkm,⟨hr.1.le,hr.2.le.trans hsv⟩,hrk.ge⟩)
    exact hr.2.not_ge (hs.2.trans hwr)
  exact ⟨w,⟨huw,hwv.2⟩,hbound,j,hj,
    le_antisymm (hbound w (right_mem_Icc.mpr huw.le) j hj) hwj⟩

end DSQG.Adaptive
