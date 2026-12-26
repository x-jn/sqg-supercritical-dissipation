/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Grad

/-!
# The short forward interval for observation-dependent bounds

A first crossing before the observation is necessary. Otherwise the
initial margins and the gradient estimate keep all the monitored moments
below their respective levels until the finite maximal endpoint.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder Cascade
open Cascade.Wide (Z5 Z5_cont Z5_deriv Z5_nonneg G5_nonneg v5 wide_flux_bound span slack)

variable (p : Frame) {B : Barrier}

private theorem after (hp : prepared p B) (i : ℕ) (hi : i ≤ p.J) :
    ∀ u ∈ Ioo p.t p.T, Z5 (p.M i) (p.f u) / p.K^2 ≤ B i := by
  induction n : p.J-i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    intro u hu
    have ht : p.t ∈ Ioo 0 p.T := ⟨(half_pos p.hf.1).trans_le p.ht.1,p.ht.2⟩
    have hS := sub_pos.mpr hu.1
    have hs := (p.hf.restart ht).2.1 _ hS (sub_lt_sub_right hu.2 p.t)
    let C := B i * p.K^2
    have hK := p.K_pos
    have hk := pow_pos hK 2
    have hC : 0 < C := mul_pos (hp.1.1.1 i hi) hk
    have htime : p.K * (u-p.t) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2.le p.t) hK.le).trans p.clock
    have hinit : Z5 (p.M i) (p.f p.t) < C/2 := by
      have hz := hp.2.1 i hi
      rw [Frame.h,Frame.path_zero,div_lt_iff₀ hk] at hz
      exact hz.trans_eq (by unfold C; ring)
    suffices Z5 (p.M i) (p.f ((u-p.t)+p.t)) ≤ C by
      rw [sub_add_cancel] at this
      exact (div_le_iff₀ hk).mpr this
    apply short_growth hS (Z5_cont hs p.hb p.hu (p.M_ge i))
      (show 0 < p.K * C / 2 by positivity)
    · rw [zero_add]
      linarith only [hinit,mul_le_mul_of_nonneg_right htime hC.le]
    intro r hr he
    let b := p.f (r+p.t)
    change Z5 (p.M i) b ≤ C at he
    have ha : Datum b := hs.datum_at (Ioo_subset_Icc_self hr)
    have hg : 1024 * grad (p.M i) b ≤ (1/32) * p.K := by
      apply (div_le_iff₀ hK).mp
      apply grad_light p hp.1 hi ha.2
      intro j hj
      rcases hj.1.eq_or_lt with heq|hlt
      · subst j; exact (div_le_iff₀ hk).mpr he
      exact ih (p.J-j) (by have := hj.2; omega) j hj.2 rfl _
        ⟨lt_add_of_pos_left _ hr.1,(lt_sub_iff_add_lt.mp hr.2).trans hu.2⟩
    have hF : F (v5 (p.M i)) b ≤ 512 * grad (p.M i) b * Z5 (p.M i) b :=
      (abs_le.mp (wide_flux_bound (p.M_ge i) (Or.inr rfl) ha)).2
    have hdiss := mul_nonneg p.hn.le (G5_nonneg (β:=p.β) (p.M_ge i) b)
    refine ⟨_,Z5_deriv hs p.hb p.hu (p.M_ge i) hr,?_⟩
    change 2 * (F (v5 (p.M i)) b - p.ν * Cascade.Wide.G5 p.β (p.M i) b) < _
    linarith only [hF,hdiss,mul_le_mul_of_nonneg_right hg (Z5_nonneg (p.M_ge i) b),
      mul_le_mul_of_nonneg_left he hK.le,mul_pos hK hC]

private theorem zero_bound (hl : light p B) : B 0 ≤ slack p.β ^ 2 := by
  have hroot : Real.sqrt (B 0) ≤ slack p.β :=
    (Finset.single_le_sum (f := fun j => Real.sqrt (B j))
      (fun j _ => Real.sqrt_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le p.J⟩)).trans
      (hl.2.trans (min_le_left _ _))
  simpa only [Real.sq_sqrt (hl.1.1 0 (Nat.zero_le _)).le] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2

theorem must_reach (hp : prepared p B) :
    ∃ z ∈ Icc 0 (span p.β), ∃ i ∈ Icc 0 p.J, B i ≤ p.h i z := by
  by_contra! hnone
  apply p.no_window
  intro u hu
  have hk := p.K_pos
  have ht : 0 < u := by
    have hs : 0 < p.time (span p.β) :=
      (p.time_mem ⟨(Cascade.Wide.span_pos p.hb).le,by
        unfold Frame.top; linarith [Nat.cast_nonneg (α:=ℝ) p.J]⟩).1
    exact hs.trans_le hu.1
  have ha := (p.hf.2.1 u ht hu.2).datum_at (right_mem_Icc.mpr ht.le)
  have hh : ∀ j ∈ Icc 0 p.J, Z5 (p.M j) (p.f u) / p.K^2 ≤ B j := by
    intro j hj
    rcases le_or_gt u p.t with ht'|ht'
    · let z := p.K * (p.t-u)
      have hz : z ∈ Icc 0 (span p.β) :=
        ⟨mul_nonneg hk.le (sub_nonneg.mpr ht'),
          (le_div_iff₀' hk).mp (sub_le_comm.mp hu.1)⟩
      have hz' : p.time z = u := by
        unfold Frame.time z; rw [mul_div_cancel_left₀ _ hk.ne',sub_sub_cancel]
      have h := hnone z hz j hj
      rw [Frame.h,Frame.path,hz'] at h
      exact h.le
    · exact after p hp j hj.2 u ⟨ht',hu.2⟩
  have hg := grad_light p hp.1 (Nat.zero_le _) ha.2 hh
  have hb := (hh 0 ⟨le_rfl,Nat.zero_le _⟩).trans (zero_bound p hp.1)
  rw [Frame.M_zero,div_le_iff₀ hk] at hg
  rw [Frame.M_zero,div_le_iff₀ (pow_pos hk 2),← mul_pow] at hb
  exact ⟨hb,by linarith only [hg,hk]⟩

end DSQG.Adaptive
