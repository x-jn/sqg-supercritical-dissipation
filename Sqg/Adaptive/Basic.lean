/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs
import Mathlib.Tactic.FieldSimp

/-! # Positivity and exact cutoff identities for finite sums -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span span_pos slack)
variable (p : Frame) {B : Barrier} {m i : ℕ} {z : ℝ}

theorem part_nn (hr : regular p B) (hi : i < p.J) (hz : z ∈ Icc 0 p.top) :
    0 ≤ part p B i z :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (p.diff_nonneg hi hz)) (hr.1 _ hi.le).le

theorem diff_le (hr : regular p B) (hi : i < p.J) (hz : z ∈ Icc 0 p.top)
    (ht : z ≤ span p.β + i) : p.diff i z ≤ factor p.β * part p B i z * B i := by
  have hn := Real.rpow_pos_of_pos p.N_pos p.β
  have ha : speed p i * z ≤ 2 * span p.β := by
    unfold speed
    rw [mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hn).mpr
      ((mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos (p.M_pos i) _).le).trans
        (p.clock_bound i hi.le))) (by norm_num)
  have he : 1 ≤ factor p.β * Real.exp (-speed p i * z) := by
    rw [factor,← Real.exp_add,neg_mul]
    exact Real.one_le_exp (by linarith only [ha])
  rw [part,mul_assoc,div_mul_cancel₀ _ (hr.1 i hi.le).ne',← mul_assoc]
  exact le_mul_of_one_le_left (p.diff_nonneg hi hz) he

theorem sum_part_le (hr : regular p B) (hz : z ∈ Icc 0 p.top) (m : ℕ) :
    (∑ i ∈ Finset.Ico m p.J, part p B i z) ≤ bill p B m z := by
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
  apply le_mul_of_one_le_left (part_nn p hr hb hz)
  have hs : (m:ℝ) / ((i:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr ((Nat.cast_le.mpr ha).trans (le_add_of_nonneg_right zero_le_one))
  linarith only [hs]

theorem cost_pos (hr : regular p B) (hm : m ≤ p.J) : 0 < cost p B m := by
  refine add_pos_of_pos_of_nonneg (mul_pos ampl_pos (Real.sqrt_pos.mpr (hr.1 _ hm)))
    (mul_nonneg (toll_pos p.hb).le (Finset.sum_nonneg ?_))
  intro i hi
  exact mul_nonneg (by positivity) (hr.1 _ (Finset.mem_Ico.mp hi).2.le).le

theorem bill_split (m : ℕ) (z : ℝ) (B : Barrier) :
    bill p B m z = feePart p B m z + remain p B m z := by
  rw [bill,feePart,remain,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fee_nn (hr : regular p B) (hz : z ∈ Icc 0 p.top) (m : ℕ) : 0 ≤ feePart p B m z := by
  refine Finset.sum_nonneg fun i hi => div_nonneg ?_ (by positivity)
  exact part_nn p hr (Finset.mem_Ico.mp hi).2 hz

theorem fee_le_bill (hr : regular p B) (hz : z ∈ Icc 0 p.top) (m : ℕ) :
    feePart p B m z ≤ bill p B m z := by
  refine le_trans ?_ (sum_part_le p hr hz m)
  exact Finset.sum_le_sum fun i hi =>
    div_le_self (part_nn p hr (Finset.mem_Ico.mp hi).2 hz)
      (le_add_of_nonneg_left (by positivity))

theorem due_step (hm : m ≤ p.J) (B : Barrier) :
    due p B m = 128 * span p.β * cost p B m + due p B (m+1) := by
  have he : Finset.Icc m p.J = insert m (Finset.Icc (m+1) p.J) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  rw [due,he,Finset.sum_insert (by simp),mul_add,due]

theorem remain_step (hi : i < p.J) (B : Barrier) (z : ℝ) :
    remain p B i z = part p B i z + bill p B (i+1) z := by
  have he : Finset.Ico i p.J = insert i (Finset.Ico (i+1) p.J) := by
    ext j; simp only [Finset.mem_Ico,Finset.mem_insert]; omega
  rw [remain,he,Finset.sum_insert (by simp),div_self (by positivity),bill,Nat.cast_succ]
  norm_num

theorem due_nn (hr : regular p B) (m : ℕ) : 0 ≤ due p B m :=
  mul_nonneg (mul_nonneg (by norm_num) (span_pos p.hb).le)
    (Finset.sum_nonneg fun i hi => (cost_pos p hr (Finset.mem_Icc.mp hi).2).le)

theorem pot_nn (hr : regular p B) (hz : z ∈ Icc 0 p.top) (m : ℕ) : 0 ≤ pot p B m z :=
  add_nonneg ((fee_nn p hr hz m).trans (fee_le_bill p hr hz m)) (due_nn p hr m)

end DSQG.Adaptive
