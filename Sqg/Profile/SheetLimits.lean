/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetGain

/-!
# Degenerate total drift

For a signed scalar positive somewhere, nonnegative c+G already precludes
a stationary subsolution. The ratio is formed with c+ε+G, so no division
by zero is needed, even at a stagnation point. Compactness and Fermat's
rule make the error ε DG at a maximizing point harmless.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology Metric
variable {n : ℕ} {β ν c : ℝ} {H V : Upper n → ℝ}

private theorem bounded_contacts (h : Extension H V)
    (hA : ∀ y, 0 ≤ c + boundary H y) (hc : 0 < c)
    (hp : ∃ y, 0 < boundary V y) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y,
      (∀ z, ratio (c+ε) H V z ≤ ratio (c+ε) H V y) → y ∈ closedBall (0 : Space n) R := by
  obtain ⟨x,hx⟩ := hp
  have hx' : 0 < c+1+boundary H x := by linarith [hA x]
  have hk : 0 < ratio (c+1) H V x := div_pos hx hx'
  have hc' := half_pos hc
  obtain ⟨R,hR,hd⟩ := h.scalar.decay _ (mul_pos hk hc')
  obtain ⟨S,_,hg⟩ := h.stream.decay _ hc'
  refine ⟨max R S,hR.trans_le (le_max_left _ _),fun ε he hu y hm => ?_⟩
  rw [mem_closedBall,dist_zero_right]
  by_contra! ht
  obtain ⟨hR',hS'⟩ := max_le_iff.mp ht.le
  have h1 : |boundary V y| < ratio (c+1) H V x * (c/2) :=
    hd _ (atHeight_mem le_rfl y) (by simpa only [norm_atHeight_zero] using hR')
  have h2 : |boundary H y| < c/2 :=
    hg _ (atHeight_mem le_rfl y) (by simpa only [norm_atHeight_zero] using hS')
  have h3 : c/2 < c+ε+boundary H y := by linarith only [(abs_lt.mp h2).1,he]
  have hy : ratio (c+ε) H V y < ratio (c+1) H V x := by
    apply (div_lt_iff₀ (hc'.trans h3)).mpr
    exact ((le_abs_self _).trans_lt h1).trans_le (mul_le_mul_of_nonneg_left h3.le hk.le)
  have hxε : ratio (c+1) H V x ≤ ratio (c+ε) H V x :=
    div_le_div_of_nonneg_left hx.le (by linarith [hA x]) (by linarith)
  exact hy.not_ge (hxε.trans (hm x))

private theorem shift_threshold {G : Space n → ℝ}
    (hd : ContDiff ℝ 1 G) (hA : ∀ y, 0 ≤ c + G y) (hc : 0 < c)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ y ∈ closedBall (0 : Space n) R,
      ε * radial G y < (1+c) * (c+ε+G y) := by
  let g := radial G
  let w := fun y => ((1+c) * (c+G y) + max 0 (1+c-g y)) / (1 + |g y|)
  have hg : Continuous g := (hd.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hw : Continuous w :=
    ((continuous_const.mul (continuous_const.add hd.continuous)).add
      (continuous_const.max (continuous_const.sub hg))).div
        (continuous_const.add hg.abs) (fun _ => by positivity)
  have hp (x : Space n) : 0 < w x := by
    apply div_pos _ (by positivity)
    rcases (hA x).eq_or_lt with hx | hx
    · have hm : IsLocalMin G x := Eventually.of_forall (fun y => by
        change G x ≤ G y
        linarith [hA y])
      have hg0 : g x = 0 := by
        unfold g radial
        rw [hm.fderiv_eq_zero]
        rfl
      rw [hg0,← hx,mul_zero,zero_add,sub_zero]
      exact (show 0 < 1+c by positivity).trans_le (le_max_right _ _)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hx) (le_max_left _ _)
  obtain ⟨x,_,hm⟩ := (isCompact_closedBall (0 : Space n) R).exists_isMinOn
    ⟨0,mem_closedBall_self hR.le⟩ hw.continuousOn
  let ε := min 1 (w x / 2)
  have he : 0 < ε := lt_min one_pos (half_pos (hp x))
  refine ⟨ε,he,min_le_left _ _,fun y hy => ?_⟩
  have hm' : ε < w y := ((min_le_right _ _).trans_lt (half_lt_self (hp x))).trans_le (hm hy)
  have h1 := (lt_div_iff₀ (show 0 < 1 + |g y| by positivity)).mp hm'
  have ha := mul_le_mul_of_nonneg_left (hA y) (show 0 ≤ 1+c by positivity)
  change ε * g y < _
  rcases lt_or_ge (g y) (1+c) with hlt | hle
  · linarith only [ha,mul_lt_mul_of_pos_left hlt he]
  · rw [max_eq_left (sub_nonpos.mpr hle),add_zero] at h1
    have ht := mul_le_mul_of_nonneg_left (le_abs_self (g y)) he.le
    linarith only [h1,ht,he,mul_pos hc he]

/-- There is one shift ε > 0 for which the unshifted residual is
strictly positive at every maximizing point of the shifted ratio. -/
theorem Extension.shifted_gap (h : Extension H V)
    (hA : ∀ y, 0 ≤ c + boundary H y) (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hp : ∃ y, 0 < boundary V y) :
    ∃ ε : ℝ, 0 < ε ∧ (∃ x, ∀ z, ratio (c+ε) H V z ≤ ratio (c+ε) H V x) ∧
      ∀ y, (∀ z, ratio (c+ε) H V z ≤ ratio (c+ε) H V y) → 0 < residual β ν c H V y := by
  obtain ⟨R,hR,hr⟩ := bounded_contacts h hA hc hp
  obtain ⟨ε,he,he',ht⟩ := shift_threshold hdG hA hc hR
  have hpos (y : Space n) : 0 < c+ε+boundary H y := by linarith only [hA y,he]
  obtain ⟨x,hx,hm⟩ := h.signed_max hpos (add_pos hc he) hp
  refine ⟨ε,he,⟨x,hm⟩,fun y hy => ?_⟩
  let m := ratio (c+ε) H V y
  have hm0 : 0 < m := hx.trans_le (hy x)
  have hshift := ht y (hr ε he he' y hy)
  have hd : radial (boundary V) y = m * radial (boundary H) y :=
    signed_contact_derivative hpos hy (hdF y) (hdG.differentiable one_ne_zero y) y
  have hf : m * (c+ε+boundary H y) = boundary V y := div_mul_cancel₀ _ (hpos y).ne'
  have hF : 0 < boundary V y := (mul_pos hm0 (hpos y)).trans_eq hf
  have hD := h.fractional_support hb hu (add_pos hc he) hm0
    (fun z => (div_le_iff₀ (hpos z)).mp (hy z)) (hpos y) hf
  have hi := mul_pos hn ((mul_pos hF (Real.rpow_pos_of_pos hm0 β)).trans hD)
  rw [residual,hd,← hf]
  linarith only [mul_lt_mul_of_pos_left hshift hm0,hi]

theorem Extension.negative_drift (h : Extension H V)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : ContDiff ℝ 1 (boundary H))
    (hp : ∃ y, 0 < boundary V y) (he : ∀ y, residual β ν c H V y ≤ 0) :
    ∃ y, c + boundary H y < 0 := by
  by_contra! hA
  obtain ⟨_,_,⟨x,hx⟩,ht⟩ := h.shifted_gap hA hb hu hc hn hdF hdG hp
  exact (ht x hx).not_ge (he x)

end DSQG.Profile.Sheet
