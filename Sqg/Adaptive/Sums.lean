/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Control of the normalized finite sums

The comparison of adjacent barriers turns the factor 1/32 in the
difference into at most 1/8 in the normalized recurrence. The tail after
the first index then has total mass at most 9/56, even when the first
index itself is at contact.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span)

variable (p : Frame) {B : Barrier} {m i : ℕ} {z : ℝ}

private theorem telescope {m J : ℕ} (hm : m ≤ J) (q : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc m J, q i) = q m + ∑ i ∈ Finset.Ico m J, q (i+1) := by
  have hs := Finset.sum_Ico_sub q hm
  rw [Finset.sum_sub_distrib] at hs
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_succ_top hm]
  linarith only [hs]

private theorem step_quotient (hr : regular p B) (hi : i < p.J)
    (hz : z ∈ Icc 0 p.top) (ht : z ≤ span p.β + i) :
    p.h (i+1) z / B (i+1) ≤ 4 * factor p.β * part p B i z + (p.h i z / B i) / 8 := by
  have hb := hr.1 i hi.le
  have hq := div_nonneg (p.h_nn i z) hb.le
  have hf := mul_nonneg (factor_pos p.β).le (part_nn p hr hi hz)
  have hd := diff_le p hr hi hz ht
  rw [Frame.diff] at hd
  apply (div_le_iff₀ (hr.1 _ hi)).mpr
  calc
    p.h (i+1) z ≤ (factor p.β * part p B i z + (p.h i z / B i) / 32) * B i := by
      rw [add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne']
      linarith only [hd]
    _ ≤ (factor p.β * part p B i z + (p.h i z / B i) / 32) * (4 * B (i+1)) :=
      mul_le_mul_of_nonneg_left (hr.2 i hi).1
        (add_nonneg hf (div_nonneg hq (by norm_num)))
    _ = _ := by ring

private theorem tail_quotients (hr : regular p B) (hm : m ≤ p.J)
    (hz : z ∈ Icc 0 p.top) (ht : z ≤ span p.β + m) (hh : held p B m z)
    (hb : bill p B m z ≤ cap p.β) :
    (∑ i ∈ Finset.Ico m p.J, p.h (i+1) z / B (i+1)) ≤ 9/56 := by
  let q := fun i => p.h i z / B i
  have hs : (∑ i ∈ Finset.Ico m p.J, q (i+1)) ≤
      ∑ i ∈ Finset.Ico m p.J, (4 * factor p.β * part p B i z + q i / 8) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    obtain ⟨hm',hi'⟩ := Finset.mem_Ico.mp hi
    exact step_quotient p hr hi' hz (ht.trans (add_le_add le_rfl (Nat.cast_le.mpr hm')))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hs
  have hf := factor_pos p.β
  have hc : 4 * factor p.β * (∑ i ∈ Finset.Ico m p.J, part p B i z) ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left ((sum_part_le p hr hz m).trans hb)
      (show 0 ≤ 4 * factor p.β by positivity)).trans_eq ?_
    unfold cap
    field_simp
    norm_num
  have h0 : q m ≤ 1 := (div_le_one (hr.1 m hm)).mpr (hh m ⟨le_rfl,hm⟩)
  have hj : 0 ≤ q p.J := div_nonneg (p.h_nn _ _) (hr.1 _ le_rfl).le
  have he := Finset.sum_Ico_sub q hm
  rw [Finset.sum_sub_distrib] at he
  change (∑ i ∈ Finset.Ico m p.J, q (i+1)) ≤ _
  linarith only [hs,hc,h0,hj,he]

theorem quotients (hr : regular p B) (hm : m ≤ p.J) (hz : z ∈ Icc 0 p.top)
    (ht : z ≤ span p.β + m) (hh : held p B m z) (hb : bill p B m z ≤ cap p.β) :
    (∑ i ∈ Finset.Icc m p.J, p.h i z / B i) ≤ 2 := by
  rw [telescope hm]
  have h0 : p.h m z / B m ≤ 1 := (div_le_one (hr.1 m hm)).mpr (hh m ⟨le_rfl,hm⟩)
  linarith only [h0,tail_quotients p hr hm hz ht hh hb]

theorem below (hr : regular p B) (hm : m ≤ p.J) (hz : z ∈ Icc 0 p.top)
    (ht : z ≤ span p.β + m) (hh : held p B m z) (hb : bill p B m z ≤ cap p.β) :
    ∀ j ∈ Icc (m+1) p.J, p.h j z < B j := by
  rintro (_|i) ⟨h₁,h₂⟩
  · omega
  apply (div_lt_one (hr.1 _ h₂)).mp
  have hi : i ∈ Finset.Ico m p.J := Finset.mem_Ico.mpr ⟨Nat.le_of_succ_le_succ h₁,h₂⟩
  have he := Finset.single_le_sum (f := fun j => p.h (j+1) z / B (j+1))
    (fun j hj => div_nonneg (p.h_nn _ _) (hr.1 _ (Finset.mem_Ico.mp hj).2).le) hi
  exact (he.trans (tail_quotients p hr hm hz ht hh hb)).trans_lt (by norm_num)

private theorem initial_part (hr : regular p B) (hi : i < p.J) :
    part p B i 0 ≤ 2 * (p.h (i+1) 0 / B (i+1)) := by
  have hj := hr.1 (i+1) hi
  have hq := div_nonneg (p.h_nn (i+1) 0) hj.le
  rw [part,mul_zero,Real.exp_zero,one_mul,Frame.diff,div_le_iff₀ (hr.1 i hi.le)]
  calc
    p.h (i+1) 0 - p.h i 0 / 32 ≤ p.h (i+1) 0 :=
      sub_le_self _ (div_nonneg (p.h_nn _ _) (by norm_num))
    _ = p.h (i+1) 0 / B (i+1) * B (i+1) := (div_mul_cancel₀ _ hj.ne').symm
    _ ≤ p.h (i+1) 0 / B (i+1) * (2 * B i) := mul_le_mul_of_nonneg_left (hr.2 i hi).2 hq
    _ = _ := by ring

theorem bill_init (hr : regular p B) :
    bill p B 0 0 ≤ 8 * ∑ i ∈ Finset.Icc 0 p.J, p.h i 0 / B i := by
  have ht : bill p B 0 0 ≤ 4 * ∑ i ∈ Finset.Ico 0 p.J, p.h (i+1) 0 / B (i+1) := by
    rw [bill,Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Nat.cast_zero,zero_div,sub_zero]
    linarith only [initial_part p hr (Finset.mem_Ico.mp hi).2]
  have h0 := div_nonneg (p.h_nn 0 0) (hr.1 _ (Nat.zero_le p.J)).le
  have hs : 0 ≤ ∑ i ∈ Finset.Ico 0 p.J, p.h (i+1) 0 / B (i+1) :=
    Finset.sum_nonneg (fun i hi => div_nonneg (p.h_nn _ _) (hr.1 _ (Finset.mem_Ico.mp hi).2).le)
  rw [telescope (Nat.zero_le p.J)]
  linarith only [ht,h0,hs]

end DSQG.Adaptive
