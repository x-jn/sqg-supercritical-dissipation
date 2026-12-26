/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.DiffBound
public import Sqg.Ladder.Forward

/-!
# The short part of the original evolution following the observation
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder.Frame
open Set Cascade
open Cascade.Wide (Z5 Z5_cont Z5_deriv Z5_nonneg G5_nonneg v5 wide_flux_bound span slack)

variable (p : Frame) {δ : ℝ}

theorem after (hd : small p.β δ) (hq : p.quiet δ) (i : ℕ) (hi : i ≤ p.J) :
    ∀ u ∈ Ioo p.t p.T, Z5 (p.M i) (p.f u) / p.K^2 ≤ bar δ i := by
  induction n : p.J-i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    intro u hu
    have ht : p.t ∈ Ioo 0 p.T := ⟨(half_pos p.hf.1).trans_le p.ht.1,p.ht.2⟩
    have hS := sub_pos.mpr hu.1
    have hs := (p.hf.restart ht).2.1 _ hS (sub_lt_sub_right hu.2 p.t)
    let B := bar δ i * p.K^2
    have hK := p.K_pos
    have hk := pow_pos hK 2
    have hB : 0 < B := mul_pos (bar_pos hd.1 i) hk
    have htime : p.K * (u-p.t) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2.le p.t) hK.le).trans p.clock
    have hinit : Z5 (p.M i) (p.f p.t) < B/2 := by
      have hz := (hq i hi).trans_lt (margin_small p.hb hd.1 i)
      rw [h,path_zero,div_lt_iff₀ hk] at hz
      exact hz.trans_eq (by unfold B; ring)
    suffices Z5 (p.M i) (p.f ((u-p.t)+p.t)) ≤ B by
      rw [sub_add_cancel] at this
      exact (div_le_iff₀ hk).mpr this
    apply short_growth hS (Z5_cont hs p.hb p.hu (p.M_ge i))
      (show 0 < p.K * B / 2 by positivity)
    · rw [zero_add]
      linarith only [hinit,mul_le_mul_of_nonneg_right htime hB.le]
    intro r hr he
    let b := p.f (r+p.t)
    change Z5 (p.M i) b ≤ B at he
    have ha : Datum b := hs.datum_at (Ioo_subset_Icc_self hr)
    have hg : 1024 * grad (p.M i) b ≤ (1/1024) * p.K := by
      apply (div_le_iff₀ hK).mp
      refine (p.grad_bound hd.1 hi ha.2 ?_).trans ((budget_le p.hb hd i).trans (fee_le i))
      intro j hj
      rcases hj.1.eq_or_lt with heq|hlt
      · subst j; exact (div_le_iff₀ hk).mpr he
      exact ih (p.J-j) (by have := hj.2; omega) j hj.2 rfl _ ⟨lt_add_of_pos_left _ hr.1,(lt_sub_iff_add_lt.mp hr.2).trans hu.2⟩
    have hF : F (v5 (p.M i)) b ≤ 512 * grad (p.M i) b * Z5 (p.M i) b :=
      (abs_le.mp (wide_flux_bound (p.M_ge i) (Or.inr rfl) ha)).2
    have hdiss := mul_nonneg p.hn.le (G5_nonneg (β:=p.β) (p.M_ge i) b)
    refine ⟨_,Z5_deriv hs p.hb p.hu (p.M_ge i) hr,?_⟩
    change 2 * (F (v5 (p.M i)) b - p.ν * Cascade.Wide.G5 p.β (p.M i) b) < _
    linarith only [hF,hdiss,mul_le_mul_of_nonneg_right hg (Z5_nonneg (p.M_ge i) b),
      mul_le_mul_of_nonneg_left he hK.le,mul_pos hK hB]

theorem must_reach (hd : small p.β δ) (hq : p.quiet δ) :
    ∃ z ∈ Icc 0 (span p.β), ∃ i ∈ Icc 0 p.J, bar δ i ≤ p.h i z := by
  by_contra! hnone
  apply p.no_window
  intro u hu
  have hk := p.K_pos
  have ht : 0 < u := by
    have hs : 0 < p.time (span p.β) :=
      (p.time_mem ⟨(Cascade.Wide.span_pos p.hb).le,by unfold top; linarith [Nat.cast_nonneg (α:=ℝ) p.J]⟩).1
    exact hs.trans_le hu.1
  have ha := (p.hf.2.1 u ht hu.2).datum_at (right_mem_Icc.mpr ht.le)
  have hh : ∀ j ∈ Icc 0 p.J, Z5 (p.M j) (p.f u) / p.K^2 ≤ bar δ j := by
    intro j hj
    rcases le_or_gt u p.t with ht'|ht'
    · let z := p.K * (p.t-u)
      have hz : z ∈ Icc 0 (span p.β) :=
        ⟨mul_nonneg hk.le (sub_nonneg.mpr ht'),
          (le_div_iff₀' hk).mp (sub_le_comm.mp hu.1)⟩
      have hz' : p.time z = u := by
        unfold time z; rw [mul_div_cancel_left₀ _ hk.ne',sub_sub_cancel]
      have h := hnone z hz j hj
      rw [Frame.h,path,hz'] at h
      exact h.le
    · exact p.after hd hq j hj.2 u ⟨ht',hu.2⟩
  have hg := (p.grad_bound hd.1 (Nat.zero_le _) ha.2 hh).trans
    ((budget_le p.hb hd _).trans (fee_le 0))
  have hb := (hh 0 ⟨le_rfl,Nat.zero_le _⟩).trans ((bar_le hd.1 0).trans
    (pow_le_pow_left₀ hd.1.le hd.2.1 2))
  rw [M_zero,div_le_iff₀ hk] at hg
  rw [M_zero,div_le_iff₀ (pow_pos hk 2),← mul_pow] at hb
  exact ⟨hb,by linarith only [hg,hk]⟩

end DSQG.Ladder.Frame
