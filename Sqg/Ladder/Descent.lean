/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Contact
public import Sqg.Ladder.Ratio
public import Sqg.Ladder.Short
public import Sqg.Ladder.Smooth
public import Sqg.Ladder.Start

/-!
# Consecutive contacts and propagation of a large quotient

The arguments are written as homogeneous inequalities between two
moments. No division by either of them occurs.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder.Frame

open Set
open Cascade.Wide (span span_pos Y5_jump)

variable (p : Frame) {δ : ℝ} {i : ℕ} {u v : ℝ}

def event (δ : ℝ) (i : ℕ) (v : ℝ) : Prop :=
  0 < v ∧ v ≤ span p.β + i ∧
  (∀ z ∈ Icc 0 v, p.holds δ i z) ∧ p.h i v = bar δ i ∧
  ratio p.β i * p.h i v < p.y i v

theorem top_bound (hi : i ≤ p.J) (hv : v ≤ span p.β + i) : v ≤ p.top := by
  unfold top
  linarith only [hv,(Nat.cast_le.mpr hi : (i:ℝ) ≤ p.J)]

theorem arrive (hd : small p.β δ) (hq : p.quiet δ) (hi : i ≤ p.J)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ span p.β + i)
    (hist : ∀ z ∈ Icc 0 u, p.holds δ i z)
    (hinit : ∀ j ∈ Icc i p.J, p.h j u < bar δ j)
    (hit : ∃ z ∈ Icc u v, ∃ j ∈ Icc i p.J, bar δ j ≤ p.h j z) :
    ∃ w ∈ Ioc u v, (∀ z ∈ Icc 0 w, p.holds δ i z) ∧ p.h i w = bar δ i := by
  obtain ⟨w,hw,hw',j,hj,he⟩ := p.contact hu huv (p.top_bound hi hv) hinit hit
  have hh : ∀ z ∈ Icc 0 w, p.holds δ i z := by
    intro z hz
    rcases le_total z u with h|h
    · exact hist z ⟨hz.1,h⟩
    · exact hw' z ⟨h,hz.2⟩
  refine ⟨w,hw,hh,?_⟩
  rcases hj.1.eq_or_lt with h|h
  · rwa [h]
  exact False.elim ((p.below_all hd hq (hu.trans hw.1.le) (hw.2.trans hv) hh j
    ⟨h,hj.2⟩).ne he)

theorem first (hd : small p.β δ) (hq : p.quiet δ) :
    ∃ v, p.event δ 0 v := by
  have hi (i : ℕ) (h : i ∈ Icc 0 p.J) : p.h i 0 < bar δ i := by
    linarith only [hq i h.2,margin_small p.hb hd.1 i,bar_pos hd.1 i]
  have hist : ∀ z ∈ Icc (0:ℝ) 0, p.holds δ 0 z := by
    intro z hz
    rw [le_antisymm hz.2 hz.1]
    exact fun i h => (hi i h).le
  obtain ⟨v,hv,hh,he⟩ := p.arrive hd hq (Nat.zero_le _) le_rfl (span_pos p.hb).le
    (by simp) hist hi (p.must_reach hd hq)
  have ht : v ≤ span p.β + ((0:ℕ):ℝ) := by simpa using hv.2
  have ht' := p.top_bound (Nat.zero_le _) ht
  refine ⟨v,hv.1,ht,hh,he,?_⟩
  by_contra! hy
  have hrate (z : ℝ) (hz : z ∈ Icc 0 v) : p.rate 0 z ≤ 1 :=
    (p.rate_bound hd.1 (Nat.zero_le _) ⟨hz.1,hz.2.trans ht'⟩ (hh z hz)).trans
      ((budget_le p.hb hd 0).trans ((fee_le 0).trans (by norm_num)))
  have h := (p.transport le_rfl hv.1 ht' zero_lt_one (ratio_ge p.hb 0) hrate hy).2
  rw [sub_zero,he] at h
  have hr := zero_lt_one.trans_le (ratio_ge p.hb 0)
  have hv' := hv.1
  have hc : (1 + 2*(ratio p.β 0 * Real.exp (2*1*v))^p.β)*v ≤ charge p.β := by
    have he' := Real.exp_le_exp.mpr
      (show 2*1*v ≤ 2*span p.β by linarith only [hv.2])
    have ha := Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left he' hr.le) p.hb.le
    unfold charge
    exact mul_le_mul (by linarith only [ha]) hv.2 hv'.le (by positivity)
  exact (margin_charge p.hb hd.1).not_ge (h.trans (mul_le_mul (Real.exp_le_exp.mpr hc)
    (hq 0 (Nat.zero_le _)) (p.h_nn 0 _) (Real.exp_pos _).le))

theorem jump_y (hi : i < p.J) (hv : v ∈ Icc 0 p.top) :
    p.y i v ≤ 32 * p.y (i+1) v := by
  have hk := p.K_pos
  have hn := p.N_pos
  rw [y,y,p.M_step hi,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Y5_jump (p.path_datum hv).2 (p.M_ge _)) (by positivity)

theorem next_reached (hd : small p.β δ) (hi : i < p.J) (he : p.event δ i v) :
    ∃ z ∈ Icc v (v+1), ∃ j ∈ Icc (i+1) p.J, bar δ j ≤ p.h j z := by
  obtain ⟨hv,hv',_,he,hy⟩ := he
  have ht : v+1 ≤ p.top := by
    unfold top
    linarith only [hv',(Nat.cast_le.mpr hi.le : (i:ℝ) ≤ p.J)]
  by_contra! hn
  have hs : ∀ z ∈ Icc v (v+1), p.h (i+1) z ≤ bar δ (i+1) ∧ p.rate (i+1) z ≤ 1 := by
    intro z hz
    have hh : p.holds δ (i+1) z := fun j hj => (hn z hz j hj).le
    have ht' : z ∈ Icc 0 p.top := ⟨hv.le.trans hz.1,hz.2.trans ht⟩
    exact ⟨hh _ ⟨le_rfl,hi⟩,(p.rate_bound hd.1 hi ht' hh).trans ((budget_le p.hb hd _).trans
      ((fee_le _).trans (by norm_num)))⟩
  have jmp := p.jump_y hi ⟨hv.le,p.top_bound hi.le hv'⟩
  have hs' := p.unit_smooth hv.le ht (bar_pos hd.1 _) hs
  have hb := mul_le_mul_of_nonneg_left (bar_adjacent hd.1 i).2 (zero_le_one.trans (unitCost_ge p.hb))
  rw [he] at hy
  linarith only [hy,jmp,hs',hb,mul_lt_mul_of_pos_right (ratio_large p.hb i) (bar_pos hd.1 i)]

theorem advance (hd : small p.β δ) (hq : p.quiet δ) (hi : i < p.J)
    (he : p.event δ i v) : ∃ w, p.event δ (i+1) w := by
  have hr := p.next_reached hd hi he
  obtain ⟨hv,hv',hh,he,hy⟩ := he
  have ht : v+1 ≤ span p.β + ((i+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith
  have h0 := p.below_all hd hq hv.le hv' hh
  obtain ⟨w,hw,hw',hew⟩ := p.arrive hd hq hi hv.le (le_add_of_nonneg_right zero_le_one) ht
    (fun z hz => (hh z hz).lower (Nat.le_succ i)) h0 hr
  have ht' := p.top_bound hi (hw.2.trans ht)
  refine ⟨w,hv.trans hw.1,hw.2.trans ht,hw',hew,?_⟩
  by_contra! hb
  have hg (z : ℝ) (hz : z ∈ Icc v w) : p.rate (i+1) z ≤ budget δ (i+1) :=
    p.rate_bound hd.1 hi ⟨hv.le.trans hz.1,hz.2.trans ht'⟩ (hw' z ⟨hv.le.trans hz.1,hz.2⟩)
  have hpos := budget_pos hd.1 (i+1)
  have hnext := (p.transport hv.le hw.1 ht' hpos (ratio_ge p.hb (i+1)) hg hb).1
  have hjmp := p.jump_y hi ⟨hv.le,p.top_bound hi.le hv'⟩
  have hdiff := p.diff_bound hd hq hi hv.le hv' hh
  rw [diff,← he] at hdiff
  have hcomp : 32 * p.h (i+1) v ≤ (1 + 32 * fee i) * p.h i v := by linarith only [hdiff]
  have hq' := zero_le_one.trans (ratio_ge p.hb (i+1))
  have hexp := Real.exp_le_exp.mpr (show 2 * budget δ (i+1) * (w-v) ≤ 2 * budget δ (i+1) by
    linarith only [mul_le_mul_of_nonneg_left hw.2 hpos.le])
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hq') (p.h_nn (i+1) v)
  have h2 := mul_le_mul_of_nonneg_left hcomp
    (mul_nonneg hq' (Real.exp_pos (2 * budget δ (i+1))).le)
  have h3 := mul_le_mul_of_nonneg_right (ratio_step p.hb hd i) (p.h_nn i v)
  linarith only [hjmp,hy,hnext,h1,h2,h3]

theorem not_quiet (hd : small p.β δ) (hm : mass p.a / p.K^2 < bar δ p.J) :
    ¬p.quiet δ := by
  intro hq
  have base_case : ∀ i ≤ p.J, ∃ v, p.event δ i v := by
    intro i hi
    induction i with
    | zero => exact p.first hd hq
    | succ i ih =>
      obtain ⟨v,he⟩ := ih (Nat.le_of_succ_le hi)
      exact p.advance hd hq hi he
  obtain ⟨v,hv,hv',_,he,_⟩ := base_case p.J le_rfl
  exact (p.last hm ⟨hv.le,p.top_bound le_rfl hv'⟩).ne he

end DSQG.Ladder.Frame
