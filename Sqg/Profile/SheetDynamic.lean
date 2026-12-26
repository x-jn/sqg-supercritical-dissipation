/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetGain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# An obstruction at moving ratio maxima

Consider ∂s F + E ≤ 0 in similarity time s. At a new maximum of
exp(κs) F/(c+G), the stream must drop at a rate strictly exceeding the
threshold below. This gives an estimate for general time intervals and
a necessary condition for time-periodic profiles. The extension height
is distinct from the similarity time.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology Metric
variable {n : ℕ} {β ν c a b κ : ℝ} {H V : ℝ → Upper n → ℝ}

def movingRatio (κ c : ℝ) (H V : ℝ → Upper n → ℝ) (s : ℝ) (y : Space n) : ℝ :=
  Real.exp (κ*s) * ratio c (H s) (V s) y

/-- A smooth subsolution on a time slab. The sign and decay conditions
are on F alone. The trace G has the normalization in `Extension`. -/
structure Slab (β ν c a b : ℝ) (H V : ℝ → Upper n → ℝ) : Prop where
  ext : ∀ s ∈ Icc a b, Extension (H s) (V s)
  sign : ∀ s ∈ Icc a b, ∀ y, 0 ≤ boundary (V s) y
  contF : ContinuousOn (fun z : ℝ × Space n => boundary (V z.1) z.2) (Icc a b ×ˢ univ)
  contG : ContinuousOn (fun z : ℝ × Space n => boundary (H z.1) z.2) (Icc a b ×ˢ univ)
  decay : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ s ∈ Icc a b, ∀ y, R ≤ ‖y‖ → boundary (V s) y < δ
  spaceF : ∀ s ∈ Ioc a b, Differentiable ℝ (boundary (V s))
  spaceG : ∀ s ∈ Ioc a b, Differentiable ℝ (boundary (H s))
  timeF : ∀ s ∈ Ioc a b, ∀ y, DifferentiableAt ℝ (fun r => boundary (V r) y) s
  timeG : ∀ s ∈ Ioc a b, ∀ y, DifferentiableAt ℝ (fun r => boundary (H r) y) s
  equation : ∀ s ∈ Ioc a b, ∀ y,
    deriv (fun r => boundary (V r) y) s + residual β ν c (H s) (V s) y ≤ 0

private theorem derivative_at_left_max {g : ℝ → ℝ} {s d : ℝ}
    (hs : a < s) (hg : HasDerivAt g d s) (hm : ∀ r ∈ Icc a s, g r ≤ g s) : 0 ≤ d := by
  apply ge_of_tendsto (hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s))
  filter_upwards [Ioo_mem_nhdsLT hs] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨hr.1.le,hr.2.le⟩)) (sub_nonpos.mpr hr.2.le)

theorem Slab.nonlinear_contact (h : Slab β ν c a b H V) (hb : 0 < β) (hu : β < 1)
    (hc : 0 < c) (hn : 0 < ν) {s : ℝ} (hs : s ∈ Ioc a b) {y : Space n}
    (hp : 0 < movingRatio κ c H V s y)
    (hm : ∀ r ∈ Icc a b, ∀ z, movingRatio κ c H V r z ≤ movingRatio κ c H V s y) :
    deriv (fun r => boundary (H r) y) s < (κ-(1+c + ν * (ratio c (H s) (V s) y)^β)) * (c + boundary (H s) y) := by
  let w := fun r : ℝ => Real.exp (κ*r)
  let m := ratio c (H s) (V s) y
  let F := fun r => boundary (V r) y
  let G := fun r => boundary (H r) y
  have hs' : s ∈ Icc a b := ⟨hs.1.le,hs.2⟩
  have hsx := h.ext s hs'
  have hsf := h.sign s hs'
  have hw : 0 < w s := Real.exp_pos _
  have hm0 : 0 < m := (mul_pos_iff_of_pos_left hw).mp hp
  have hmy : ∀ z, ratio c (H s) (V s) z ≤ m :=
    fun z => (mul_le_mul_iff_right₀ hw).mp (hm s hs' z)
  have he : m * (c+G s) = F s := hsx.den_mul_ratio hsf hc y
  have hh (r : ℝ) (hr : r ∈ Icc a s) :
      w r * F r - (w s * m) * G r ≤ w s * F s - (w s * m) * G s := by
    have hr' : r ∈ Icc a b := ⟨hr.1,hr.2.trans hs.2⟩
    have hg : 0 < c + G r := (h.ext r hr').den_pos (h.sign r hr') hc y
    have hrm : w r * (F r / (c + G r)) ≤ w s * m := hm r hr' y
    rw [← mul_div_assoc] at hrm
    have hrq := (div_le_iff₀ hg).mp hrm
    linarith only [hrq,congrArg (fun u => w s * u) he]
  have hw' : HasDerivAt w (w s * κ) s := by
    simpa only [w,mul_one] using ((hasDerivAt_id' s).const_mul κ).exp
  have hd : 0 ≤ w s * κ * F s + w s * deriv F s - w s * m * deriv G s :=
    derivative_at_left_max hs.1
      ((hw'.mul (h.timeF s hs y).hasDerivAt).sub
        ((h.timeG s hs y).hasDerivAt.const_mul (w s * m))) hh
  have hd' : 0 ≤ κ * F s + deriv F s - m * deriv G s := by
    apply (mul_nonneg_iff_of_pos_left hw).mp
    linarith only [hd]
  have hx := hsx.nonlinear_gap hsf hb hu hc hn hm0 hmy (h.spaceF s hs y) (h.spaceG s hs y)
  have hx' : (1+c+ν*m^β) * F s < residual β ν c (H s) (V s) y := by
    have hj := (lt_div_iff₀ (hsx.den_pos hsf hc y)).mp hx
    rwa [mul_assoc,hsx.den_mul_ratio hsf hc] at hj
  have heq : deriv F s + residual β ν c (H s) (V s) y ≤ 0 := h.equation s hs y
  have hlt : m * deriv G s < (κ-(1+c+ν*m^β))*F s := by linarith only [hd',hx',heq]
  change deriv G s < (κ-(1+c+ν*m^β))*(c + G s)
  apply (mul_lt_mul_iff_right₀ hm0).mp
  rw [mul_left_comm,he]
  exact hlt

theorem Slab.contact (h : Slab β ν c a b H V) (hb : 0 < β) (hu : β < 1)
    (hc : 0 < c) (hn : 0 < ν) {s : ℝ} (hs : s ∈ Ioc a b) {y : Space n}
    (hp : 0 < movingRatio κ c H V s y)
    (hm : ∀ r ∈ Icc a b, ∀ z, movingRatio κ c H V r z ≤ movingRatio κ c H V s y) :
    deriv (fun r => boundary (H r) y) s < (κ-(1+c)) * (c + boundary (H s) y) := by
  have ht := h.nonlinear_contact hb hu hc hn hs hp hm
  have hm0 : 0 < ratio c (H s) (V s) y :=
    (mul_pos_iff_of_pos_left (Real.exp_pos (κ*s))).mp hp
  have hs' : s ∈ Icc a b := ⟨hs.1.le,hs.2⟩
  exact ht.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (le_add_of_nonneg_right (mul_nonneg hn.le (Real.rpow_nonneg hm0.le _))) _)
    ((h.ext s hs').den_pos (h.sign s hs') hc y).le)

theorem Slab.new_maximum (h : Slab β ν c a b H V) (hab : a < b) (hc : 0 < c)
    {x : Space n} (hp : 0 < movingRatio κ c H V b x)
    (hstart : ∀ z, movingRatio κ c H V a z ≤ movingRatio κ c H V b x) :
    ∃ s ∈ Ioc a b, ∃ y, 0 < movingRatio κ c H V s y ∧
      ∀ r ∈ Icc a b, ∀ z, movingRatio κ c H V r z ≤ movingRatio κ c H V s y := by
  let w := fun s : ℝ => Real.exp (κ*s)
  let f := fun z : ℝ × Space n => movingRatio κ c H V z.1 z.2
  have hw : Continuous w := by unfold w; fun_prop
  have hcont : ContinuousOn f (Icc a b ×ˢ univ) :=
    (hw.comp continuous_fst).continuousOn.mul (h.contF.div (continuousOn_const.add h.contG)
      (fun z hz => ((h.ext z.1 hz.1).den_pos (h.sign z.1 hz.1) hc z.2).ne'))
  obtain ⟨d,_,hwmax⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
    ⟨a,left_mem_Icc.mpr hab.le⟩ hw.continuousOn
  let B := movingRatio κ c H V b x
  have hw0 : 0 < w d := Real.exp_pos _
  obtain ⟨R,hR⟩ := h.decay _ (div_pos (mul_pos hp hc) hw0)
  let K := Icc a b ×ˢ closedBall (0 : Space n) (max R ‖x‖)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hbx : (b,x) ∈ K := ⟨right_mem_Icc.mpr hab.le,by
    rw [mem_closedBall,dist_zero_right]; exact le_max_right _ _⟩
  obtain ⟨⟨s,y⟩,⟨hs,_⟩,hm⟩ := hK.exists_isMaxOn ⟨_,hbx⟩
    (hcont.mono (fun _ hz => ⟨hz.1,mem_univ _⟩))
  have hbound : B ≤ f (s,y) := hm hbx
  have hall (r : ℝ) (hr : r ∈ Icc a b) (z : Space n) : f (r,z) ≤ f (s,y) := by
    rcases le_total ‖z‖ (max R ‖x‖) with hz | hz
    · apply hm
      exact ⟨hr,by rwa [mem_closedBall,dist_zero_right]⟩
    have hsmall : boundary (V r) z < B * c / w d :=
      hR r hr z ((le_max_left _ _).trans hz)
    have h0 := h.sign r hr z
    have hle := mul_le_mul_of_nonneg_right (hwmax hr) h0
    have hden := (h.ext r hr).den_pos (h.sign r hr) hc z
    have hg := (h.ext r hr).stream_nonnegative (h.sign r hr) z
    change w r * (boundary (V r) z / (c + boundary (H r) z)) ≤ f (s,y)
    rw [← mul_div_assoc]
    exact le_trans ((div_le_iff₀ hden).mpr
      ((hle.trans ((lt_div_iff₀' hw0).mp hsmall).le).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg) hp.le))) hbound
  change s ∈ Icc a b at hs
  rcases hs.1.eq_or_lt with he | he
  · subst s
    exact ⟨b,⟨hab,le_rfl⟩,x,hp,fun r hr z => (hall r hr z).trans (hstart y)⟩
  · exact ⟨s,⟨he,hs.2⟩,y,hp.trans_le hbound,hall⟩

/-- A lower bound on the stream's relative time derivative implies
strict decay of the weighted ratio wherever the final trace is positive. -/
theorem Slab.decay_of_stream (h : Slab β ν c a b H V) (hab : a < b)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hl : ∀ s ∈ Ioc a b, ∀ y, (κ-(1+c)) * (c + boundary (H s) y) ≤
      deriv (fun r => boundary (H r) y) s)
    {x : Space n} (hp : 0 < boundary (V b) x) :
    ∃ z, movingRatio κ c H V b x < movingRatio κ c H V a z := by
  by_contra! hstart
  have hbt := right_mem_Icc.mpr hab.le
  have hx := mul_pos (Real.exp_pos (κ*b))
    (div_pos hp ((h.ext b hbt).den_pos (h.sign b hbt) hc x))
  obtain ⟨s,hs,y,hy,hm⟩ := h.new_maximum hab hc hx hstart
  exact (h.contact hb hu hc hn hs hy hm).not_ge (hl s hs y)

/-- Returning to the same nonzero traces after a positive time requires
a strict logarithmic drop in the stream at some spacetime maximum. -/
theorem Slab.return_obstruction (h : Slab β ν c a b H V) (hab : a < b)
    (hb : 0 < β) (hu : β < 1) (hc : 0 < c) (hn : 0 < ν)
    (hf : boundary (V a) = boundary (V b)) (hg : boundary (H a) = boundary (H b))
    (hp : ∃ x, 0 < boundary (V b) x) :
    ∃ s ∈ Ioc a b, ∃ y, (∀ r ∈ Icc a b, ∀ z, ratio c (H r) (V r) z ≤ ratio c (H s) (V s) y) ∧
      deriv (fun r => boundary (H r) y) s < -(1+c) * (c + boundary (H s) y) := by
  have hbt := right_mem_Icc.mpr hab.le
  obtain ⟨x,hx,hmax⟩ := (h.ext b hbt).positive_max (h.sign b hbt) hc hp
  have hx' : 0 < movingRatio 0 c H V b x := by simpa [movingRatio] using hx
  have ht (z : Space n) : movingRatio 0 c H V a z ≤ movingRatio 0 c H V b x := by
    simpa [movingRatio,ratio,hf,hg] using hmax z
  obtain ⟨s,hs,y,hy,hm⟩ := h.new_maximum hab hc hx' ht
  exact ⟨s,hs,y,by simpa [movingRatio] using hm,
    by simpa only [zero_sub] using h.contact hb hu hc hn hs hy hm⟩

end DSQG.Profile.Sheet
