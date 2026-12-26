/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Intervals
public import Sqg.Floor.Window
public import Sqg.Power.Concentration

/-! # A common threshold on nested intervals at every smaller scale -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set
open Endpoint (scale scale_ge scale_succ)

variable {N M K ν β s t T : ℝ} {a : Field} {f : History}

theorem starts (hb : 0 < β) (hn : 0 < ν) (hN : 0 < N) (hM : 1 ≤ M)
    (ht : 2 * width β / rate β ν N 1 ≤ t) : 2 * width β / rate β ν N M ≤ t :=
  (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (width_pos hb).le) (rate_pos β hn hN one_pos)
    (rate_mono hb hn hN one_pos hM)).trans ht

theorem advance (hf : Solves β ν a f t)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 1 ≤ K) (hm : 2*K ≤ N)
    (ht : 2 * width β / rate β ν N 1 ≤ t)
    (hlow : Below β ν N K t f)
    (hend : U β N (f t) < allowance β ν N / factor β) :
    Below β ν N (2*K) t f := by
  have hM : 1 ≤ 2*K := by linarith only [hK]
  have hN := zero_lt_one.trans_le (hM.trans hm)
  have hstart := starts hb hn hN hM ht
  have hsub := (U_mono (hf.datum_at (right_mem_Icc.mpr hf.pos.le)).2 hb hu hM hm).trans_lt hend
  have hlt := hsub.trans_le (div_le_self (Window.allowance_positive hb hn hN).le (factor_one hb).le)
  let u := t - 2 * width β / rate β ν N (2*K)
  have hu0 : 0 ≤ u := sub_nonneg.mpr hstart
  have hut : u ≤ t := sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (width_pos hb).le)
    (rate_pos β hn hN (zero_lt_one.trans_le hM)).le)
  have hc : ContinuousOn (fun r => U β (2*K) (f r)) (Icc u t) :=
    (continuousOn_const.mul (Z_cont hf hb hu hM)).mono (Icc_subset_Icc_left hu0)
  by_contra h
  unfold Below at h
  push Not at h
  obtain ⟨s,hs,he,hr⟩ := Floor.last_crossing hut hc hlt h
  have hs0 := hu0.trans hs.1
  have ha := (hf.datum_at (show s ∈ Icc 0 t from ⟨hs0,hs.2.le⟩)).2
  have hprev := starts hb hn hN hK ht
  have hwin : t - 2 * width β / rate β ν N K + 1 / rate β ν N K ≤ s := by
    have hsu : t - 2 * width β / rate β ν N (2*K) ≤ s := hs.1
    linarith only [hsu,nested hb hu hn hN (zero_lt_one.trans_le hK)]
  have hy := smooth_at hf hb hu hn hK (by linarith only [hm,hK]) hprev hlow hwin hs.2.le
  have hrat := ratio_at_contact ha hb hu hn hN hK he hy
  have hret := retain_at hf hb hu hn hM hm hs hs0 hr hrat
  exact ((lt_div_iff₀' (factor_pos hb)).mp hsub).not_ge (he.ge.trans hret)

theorem down_to_one (hf : Solves β ν a f t)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (_hN : 1 ≤ N)
    (ht : 2 * width β / rate β ν N 1 ≤ t) (hdata : mass a ≤ allowance β ν N)
    (hend : U β N (f t) < allowance β ν N / factor β) :
    ∀ j : ℕ, scale j ≤ N → Below β ν N (scale j) t f := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [show scale 0 = 1 by simp [scale]]
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨(sub_nonneg.mpr ht).trans hs.1,hs.2⟩
    exact (U_one (hf.datum_at hs').2 hb hu).trans
      ((hf.mass_le (by linarith only [hb]) hu hn hs').trans hdata)
  | succ j ih =>
    rw [scale_succ]
    intro hj
    exact advance hf hb hu hn (scale_ge j) hj ht
      (ih (by linarith only [hj,scale_ge j])) hend

end DSQG.Power
