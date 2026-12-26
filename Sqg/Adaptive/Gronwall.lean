/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs

/-! # A simultaneous comparison for two monitored levels -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set

private theorem slope_upper {F : ℝ → ℝ} {a u v : ℝ} (huv : u < v)
    (hc : ContinuousOn F (Icc u v))
    (hd : ∀ z ∈ Ioo u v, ∃ d, HasDerivAt F d z ∧ d ≤ a) :
    F v ≤ F u + a * (v-u) := by
  have hdiff : DifferentiableOn ℝ F (Ioo u v) :=
    fun z hz => (hd z hz).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope F huv hc hdiff
  obtain ⟨d,hder,hle⟩ := hd z hz
  rw [hder.deriv] at hz'
  rw [add_comm,← sub_le_iff_le_add]
  exact (div_le_iff₀ (sub_pos.mpr huv)).mp (hz'.symm.le.trans hle)

/-- Before either monitored quantity has risen by b, the derivative bounds
hold for all three functions. The common upper speed rules out a first
contact even at the right endpoint. -/
theorem two_levels {X Y R : ℝ → ℝ} {a b u v : ℝ} (huv : u < v)
    (ha : 0 < a) (hb : a * (v-u) < b) (hx : ContinuousOn X (Icc u v))
    (hy : ContinuousOn Y (Icc u v)) (hr : ContinuousOn R (Icc u v))
    (hd : ∀ z ∈ Ioo u v, X z ≤ X u + b → Y z ≤ Y u + b →
      (∃ d, HasDerivAt X d z ∧ d ≤ a) ∧ (∃ d, HasDerivAt Y d z ∧ d ≤ a) ∧
      (∃ d, HasDerivAt R d z ∧ d ≤ a)) :
    (∀ z ∈ Icc u v, X z ≤ X u + b ∧ Y z ≤ Y u + b) ∧ R v ≤ R u + a * (v-u) := by
  let P := {z | z ∈ Icc u v ∧ X u + b ≤ X z}
  let Q := {z | z ∈ Icc u v ∧ Y u + b ≤ Y z}
  have hp : IsCompact P := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hx) (fun _ h => h.1)
  have hq : IsCompact Q := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hy) (fun _ h => h.1)
  have hnone : ¬ (P ∪ Q).Nonempty := by
    intro h
    obtain ⟨w,hw,hmin⟩ := (hp.union hq).exists_isLeast h
    have hi : w ∈ Icc u v := hw.elim (fun h => h.1) (fun h => h.1)
    have hb0 : 0 < b := (mul_pos ha (sub_pos.mpr huv)).trans hb
    have huw : u < w := hi.1.lt_of_ne (by
      intro he
      rcases hw with hw | hw
      · exact (lt_add_of_pos_right (X u) hb0).not_ge (he.symm ▸ hw.2)
      · exact (lt_add_of_pos_right (Y u) hb0).not_ge (he.symm ▸ hw.2))
    have hbefore (z : ℝ) (hz : z ∈ Ioo u w) :
        (∃ d, HasDerivAt X d z ∧ d ≤ a) ∧ (∃ d, HasDerivAt Y d z ∧ d ≤ a) := by
      have hzi : z ∈ Ioo u v := ⟨hz.1,hz.2.trans_le hi.2⟩
      have hzc := Ioo_subset_Icc_self hzi
      have hzX : X z ≤ X u + b := le_of_not_gt
        (fun hgt => hz.2.not_ge (hmin (Or.inl ⟨hzc,hgt.le⟩)))
      have hzY : Y z ≤ Y u + b := le_of_not_gt
        (fun hgt => hz.2.not_ge (hmin (Or.inr ⟨hzc,hgt.le⟩)))
      have hz' := hd z hzi hzX hzY
      exact ⟨hz'.1,hz'.2.1⟩
    have hlt := (mul_le_mul_of_nonneg_left (sub_le_sub_right hi.2 u) ha.le).trans_lt hb
    rcases hw with hw | hw
    · have hle := slope_upper huw (hx.mono (Icc_subset_Icc_right hi.2))
        (fun z hz => (hbefore z hz).1)
      exact (hle.trans_lt (add_lt_add_right hlt _)).not_ge hw.2
    · have hle := slope_upper huw (hy.mono (Icc_subset_Icc_right hi.2))
        (fun z hz => (hbefore z hz).2)
      exact (hle.trans_lt (add_lt_add_right hlt _)).not_ge hw.2
  have hbounds (z : ℝ) (hz : z ∈ Icc u v) : X z ≤ X u + b ∧ Y z ≤ Y u + b :=
    ⟨le_of_not_gt (fun hgt => hnone ⟨z,Or.inl ⟨hz,hgt.le⟩⟩),
     le_of_not_gt (fun hgt => hnone ⟨z,Or.inr ⟨hz,hgt.le⟩⟩)⟩
  refine ⟨hbounds,slope_upper huv hr ?_⟩
  intro z hz
  obtain ⟨hzX,hzY⟩ := hbounds z (Ioo_subset_Icc_self hz)
  exact (hd z hz hzX hzY).2.2

end DSQG.Adaptive
