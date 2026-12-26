/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetDissipation

/-!
# The lifted affine sheet and its normalized residual

The estimate works in every base dimension and even without radial
symmetry. In the affine sheet application the base has dimension three
and c = β⁻¹. The strictly positive integral gives a strict residual gap.
No boundedness of the residual is needed for the pointwise estimate.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology Metric
variable {n : ℕ} {β ν c : ℝ} {H V : Upper n → ℝ}

def ratio (c : ℝ) (H V : Upper n → ℝ) (y : Space n) : ℝ :=
  boundary V y / (c + boundary H y)

def radial (f : Space n → ℝ) (y : Space n) : ℝ := fderiv ℝ f y y

def residual (β ν c : ℝ) (H V : Upper n → ℝ) (y : Space n) : ℝ :=
  (1+c) * boundary V y + (c + boundary H y) * radial (boundary V) y -
    radial (boundary H) y * boundary V y + ν * fractional β V y

def normalized (β ν c : ℝ) (H V : Upper n → ℝ) (y : Space n) : ℝ :=
  residual β ν c H V y / (c + boundary H y)

theorem Extension.den_pos (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) (y : Space n) : 0 < c + boundary H y :=
  add_pos_of_pos_of_nonneg hc (h.stream_nonnegative hf y)

theorem Extension.den_mul_ratio (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) (y : Space n) : ratio c H V y * (c + boundary H y) = boundary V y :=
  div_mul_cancel₀ _ (h.den_pos hf hc y).ne'

theorem Extension.ratio_continuous (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) : Continuous (ratio c H V) :=
  h.scalar.boundary_continuous.div (continuous_const.add h.stream.boundary_continuous)
    (fun y => (h.den_pos hf hc y).ne')

/-- The denominator need only be positive pointwise. No uniform
lower bound is assumed. Both traces decay at infinity. -/
theorem Extension.signed_max (h : Extension H V) (hA : ∀ y, 0 < c + boundary H y)
    (hc : 0 < c) (hp : ∃ y, 0 < boundary V y) :
    ∃ y, 0 < ratio c H V y ∧ ∀ z, ratio c H V z ≤ ratio c H V y := by
  obtain ⟨x,hx⟩ := hp
  have hk : 0 < ratio c H V x := div_pos hx (hA x)
  have hc' := half_pos hc
  obtain ⟨R,_,hd⟩ := h.scalar.decay _ (mul_pos hk hc')
  obtain ⟨S,_,hg⟩ := h.stream.decay _ hc'
  let L := max R S
  have hl (z : Space n) (hz : L ≤ ‖z‖) : ratio c H V z < ratio c H V x := by
    apply (div_lt_iff₀ (hA z)).mpr
    obtain ⟨hz',hz''⟩ := max_le_iff.mp hz
    have hb : |boundary V z| < ratio c H V x * (c/2) :=
      hd _ (atHeight_mem le_rfl z) (by simpa only [norm_atHeight_zero] using hz')
    have hb' : |boundary H z| < c/2 :=
      hg _ (atHeight_mem le_rfl z) (by simpa only [norm_atHeight_zero] using hz'')
    exact ((le_abs_self _).trans_lt hb).trans_le
      (mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.mp hb').1]) hk.le)
  have hcont : Continuous (ratio c H V) :=
    h.scalar.boundary_continuous.div (continuous_const.add h.stream.boundary_continuous)
      (fun y => (hA y).ne')
  have hxr : ‖x‖ < L := lt_of_not_ge (fun hh => (hl x hh).false)
  have hx' : x ∈ closedBall (0 : Space n) L := by rw [mem_closedBall,dist_zero_right]; exact hxr.le
  obtain ⟨y,_,hm⟩ := (isCompact_closedBall (0 : Space n) L).exists_isMaxOn ⟨x,hx'⟩
    hcont.continuousOn
  refine ⟨y,hk.trans_le (hm hx'),fun z => ?_⟩
  rcases le_total L ‖z‖ with hz | hz
  · exact (hl z hz).le.trans (hm hx')
  · exact hm (by rwa [mem_closedBall,dist_zero_right])

theorem Extension.positive_max (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) (hp : ∃ y, 0 < boundary V y) :
    ∃ y, 0 < ratio c H V y ∧ ∀ z, ratio c H V z ≤ ratio c H V y :=
  h.signed_max (h.den_pos hf hc) hc hp

theorem Extension.contact_le (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) {y : Space n} (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (z : Space n) : boundary V z ≤ boundary (ratio c H V y • H) z + ratio c H V y * c := by
  have hh := (div_le_iff₀ (h.den_pos hf hc z)).mp (hm z)
  rw [mul_add,add_comm] at hh
  exact hh

/-- The vertical Poisson values are bounded by their initial value on
the line over the contact point. -/
theorem Extension.vertical_comparison (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) {y : Space n} (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    {t : ℝ} (ht : 0 ≤ t) : V (atHeight t y) ≤ boundary V y := by
  have hm0 : 0 ≤ ratio c H V y := div_nonneg (hf y) (h.den_pos hf hc y).le
  have hh := h.scalar.le_of_trace_le (h.stream.smul _) (mul_nonneg hm0 hc.le)
    (h.contact_le hf hc hm) (atHeight_mem ht y)
  have hd : H (atHeight t y) ≤ boundary H y := h.monotone_vertical hf y le_rfl ht ht
  rw [Pi.smul_apply,smul_eq_mul] at hh
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hd hm0) le_rfl).trans_eq
    (by rw [add_comm,← mul_add,h.den_mul_ratio hf hc]))

theorem Extension.fractional_at_contact (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) {y : Space n}
    (hp : 0 < ratio c H V y) (hm : ∀ z, ratio c H V z ≤ ratio c H V y) :
    0 < fractional β V y := by
  apply h.fractional_pos hb hu
  · rw [← h.den_mul_ratio hf hc y]
    exact mul_pos hp (h.den_pos hf hc y)
  · exact fun _ ht => h.vertical_comparison hf hc hm ht.le

theorem signed_contact_derivative (hA : ∀ y, 0 < c + boundary H y)
    {y : Space n} (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y)
    (e : Space n) :
    fderiv ℝ (boundary V) y e = ratio c H V y * fderiv ℝ (boundary H) y e := by
  let m := ratio c H V y
  have hmax : IsLocalMax (fun z => boundary V z - m * boundary H z) y := by
    apply Filter.Eventually.of_forall
    intro z
    have hmz : boundary V z ≤ m * (c + boundary H z) :=
      (div_le_iff₀ (hA z)).mp (hm z)
    have hmy : m * (c + boundary H y) = boundary V y := div_mul_cancel₀ _ (hA y).ne'
    change boundary V z - m * boundary H z ≤ boundary V y - m * boundary H y
    linarith only [hmz,hmy]
  have hd := hmax.hasFDerivAt_eq_zero (hdF.hasFDerivAt.sub (hdG.hasFDerivAt.const_smul m))
  exact sub_eq_zero.mp (congrArg (fun L : Space n →L[ℝ] ℝ => L e) hd)

theorem Extension.contact_derivative (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hc : 0 < c) {y : Space n} (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y)
    (e : Space n) :
    fderiv ℝ (boundary V) y e = ratio c H V y * fderiv ℝ (boundary H) y e :=
  signed_contact_derivative (h.den_pos hf hc) hm hdF hdG e

theorem Extension.residual_gap (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν) {y : Space n}
    (hp : 0 < ratio c H V y) (hm : ∀ z, ratio c H V z ≤ ratio c H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y) :
    (1+c) * ratio c H V y < normalized β ν c H V y := by
  apply (lt_div_iff₀ (h.den_pos hf hc y)).mpr
  have hd : radial (boundary V) y = ratio c H V y * radial (boundary H) y :=
    h.contact_derivative hf hc hm hdF hdG y
  have he := h.den_mul_ratio hf hc y
  have hh : (c + boundary H y) * radial (boundary V) y -
      radial (boundary H) y * boundary V y = 0 := by
    rw [hd,← he]
    ring
  have hpos := mul_pos hn (h.fractional_at_contact hf hb hu hc hp hm)
  rw [residual, mul_assoc, he]
  linarith only [hpos,hh]

/-- Strict pointwise version of the normalized residual estimate.
The right side needs no supremum or boundedness hypothesis. -/
theorem Extension.max_residual (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : Differentiable ℝ (boundary H))
    (hp : ∃ y, 0 < boundary V y) :
    ∃ y, ratio c H V y = (⨆ z, ratio c H V z) ∧
      0 < (1+c) * ratio c H V y ∧ (1+c) * ratio c H V y < normalized β ν c H V y := by
  obtain ⟨y,hy,hm⟩ := h.positive_max hf hc hp
  refine ⟨y,?_,mul_pos (by positivity) hy,h.residual_gap hf hb hu hc hn hy hm (hdF y) (hdG y)⟩
  exact (ciSup_eq_of_forall_le_of_forall_lt_exists_gt hm (fun _ hlt => ⟨y,hlt⟩)).symm

theorem Extension.sup_residual (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : Differentiable ℝ (boundary H))
    (hp : ∃ y, 0 < boundary V y) (hr : BddAbove (range (normalized β ν c H V))) :
    0 < (1+c) * (⨆ z, ratio c H V z) ∧
      (1+c) * (⨆ z, ratio c H V z) < ⨆ z, normalized β ν c H V z := by
  obtain ⟨y,he,h0,h1⟩ := h.max_residual hf hb hu hc hn hdF hdG hp
  rw [← he]
  exact ⟨h0,h1.trans_le (le_ciSup hr y)⟩

theorem Extension.zero_of_residual_nonpos (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hdF : Differentiable ℝ (boundary V)) (hdG : Differentiable ℝ (boundary H))
    (hr : ∀ y, residual β ν c H V y ≤ 0) :
    boundary V = 0 := by
  funext x
  refine le_antisymm (le_of_not_gt (fun hp => ?_)) (hf x)
  obtain ⟨y,_,h0,h1⟩ := h.max_residual hf hb hu hc hn hdF hdG ⟨x,hp⟩
  exact (h0.trans h1).not_ge (div_nonpos_of_nonpos_of_nonneg (hr y) (h.den_pos hf hc y).le)

end DSQG.Profile.Sheet
