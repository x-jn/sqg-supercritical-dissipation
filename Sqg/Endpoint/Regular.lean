/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Propagation

/-! # Uniform regularity from a small critical tail -/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint
open Set Filter Topology

variable {β ν S L B : ℝ} {a b : Field} {f : History} {i : ℕ}

def budget (L : ℝ) (a : Field) : ℝ :=
  1 + max (sob 5 a) (8 * L^10 * excess a)

def upper (L : ℝ) (a : Field) : ℝ :=
  4096 * (mass a + budget L a)

theorem low_budget (hL : 1 ≤ L) (hb : Rapid b)
    (he : excess b ≤ excess a) : 2 * Y L b < budget L a := by
  have hlo := (Y_le_excess hb hL).trans
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * L ^ 10))
  unfold budget
  linarith only [hlo, le_max_right (sob 5 a) (8 * L^10 * excess a)]

theorem caps_bounded (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hB : 0 < B)
    (hs : 65536 * (factor β * B) ≤ ν) (hL : 1 ≤ L)
    (hA : 65536 * drift i a ≤ ν * L^β)
    (ht : ∀ t ∈ Ioo 0 S, Tail β B i (f t)) (j : ℕ) :
    Y (scale j) (f S) ≤ budget L a := by
  have ha := (hf.datum_at (left_mem_Icc.mpr hf.pos.le)).2
  rw [hf.initial] at ha
  have hL0 := zero_lt_one.trans_le hL
  apply barrier hf.pos (Y_cont hf hb hu _)
  · rw [hf.initial]
    exact (Y_le_sob ha _).trans_lt (lt_add_of_pos_of_le zero_lt_one (le_max_left _ _))
  intro t htime hc
  have htc := Ioo_subset_Icc_self htime
  have hd := hf.datum_at htc
  have he := hf.excess_le hb hu hn htc
  have hlo := low_budget hL hd.2 he
  have hy : 0 < Y (scale j) (f t) := by linarith only [Y_nonneg L (f t), hc, hlo]
  have hgt : L < scale j := by
    by_contra! hle
    have hR := scale_ge j
    have hy' := (Y_le_excess hd.2 hR).trans
      (mul_le_mul (by gcongr) he (excess_nonneg hd.2)
        (show 0 ≤ 4 * L ^ 10 by positivity) :
        4 * scale j^10 * excess (f t) ≤ 4 * L^10 * excess a)
    unfold budget at hc
    linarith only [hy', hc, hy, le_max_right (sob 5 a) (8 * L^10 * excess a)]
  have hl : L^β * Y (scale j) (f t) ≤ 4 * D β (scale j) (f t) := by
    have hxy : Y (scale j) (f t) ≤ 2 * (Y (scale j) (f t) - Y L (f t)) := by
      linarith only [hlo,hc]
    linarith only [mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg hL0.le β),
      D_lower_of_le hd.2 hb hu hL hgt.le,D_nonneg β (scale j) (f t)]
  have hstrict := inward hb hu hn hB hs (dyadic_large (hL.trans_lt hgt)) hL0 hA hd
    (hf.mass_le hb hu hn htc) (ht t htime) hy hl
  exact ⟨_, Y_deriv hf hb hu _ htime, mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hstrict)⟩

theorem tail_bound (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hB : 0 < B)
    (hs : 65536 * (factor β * B) ≤ ν) (hL : 1 ≤ L)
    (hA : 65536 * drift i a ≤ ν * L^β)
    (ht : ∀ t ∈ Ioo 0 S, Tail β B i (f t)) :
    sob 5 (f S) ≤ upper L a := by
  have hc := caps_bounded hf hb hu hn hB hs hL hA ht
  have ht' := right_mem_Icc.mpr hf.pos.le
  refine (sob_of_caps (hf.datum_at ht') hc).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left (hf.mass_le hb hu hn ht') _) (by norm_num)

end DSQG.Endpoint
