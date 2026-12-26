/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Parameters

/-!
# An observation size and its three uses

The constant is independent of the cutoff index and of the solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder
open Cascade.Wide

variable {δ β : ℝ}

def tolerance (β δ : ℝ) :=
  δ^2 / (4096 * Real.exp (2 * span β + charge β))

theorem charge_pos (hb : 0 < β) : 0 < charge β := by
  have hr := zero_lt_one.trans_le (ratio_ge hb 0)
  have hl := span_pos hb
  unfold charge; positivity

theorem tolerance_pos (_hb : 0 < β) (hd : 0 < δ) : 0 < tolerance β δ := by
  unfold tolerance; positivity

theorem tolerance_cost (hd : 0 < δ) {s : ℝ}
    (hs : s ≤ 2 * span β + charge β) (i : ℕ) :
    Real.exp s * margin (tolerance β δ) i ≤ fee i / 4 * bar δ i := by
  have hx := base_pos i
  rw [margin,tolerance,bar_eq,fee]
  calc
    _ ≤ Real.exp (2 * span β + charge β) *
        (δ^2 / (4096 * Real.exp (2 * span β + charge β)) / base i ^ 10) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (by positivity)
    _ = _ := by
      have he := Real.exp_pos (2 * span β + charge β)
      field_simp
      ring

theorem margin_small (hb : 0 < β) (hd : 0 < δ) (i : ℕ) :
    margin (tolerance β δ) i < bar δ i / 2 := by
  have h := tolerance_cost hd (show 0 ≤ 2 * span β + charge β by
    linarith only [span_pos hb,charge_pos hb]) i
  rw [Real.exp_zero,one_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right (fee_le i) (bar_pos hd i).le,bar_pos hd i]

theorem margin_charge (hb : 0 < β) (hd : 0 < δ) :
    Real.exp (charge β) * margin (tolerance β δ) 0 < bar δ 0 := by
  have h := tolerance_cost hd (show charge β ≤ 2 * span β + charge β by
    linarith only [span_pos hb]) 0
  linarith only [h,mul_le_mul_of_nonneg_right (fee_le 0) (bar_pos hd 0).le,bar_pos hd 0]

theorem margin_diff (hb : 0 < β) (hd : small β δ) (i : ℕ) :
    Real.exp (2 * span β) * (margin (tolerance β δ) (i+1) +
      2 * budget δ i * bar δ i * (span β + i)) ≤ fee i * bar δ i := by
  have h := tolerance_cost hd.1 (show 2 * span β ≤ 2 * span β + charge β from
    le_add_of_nonneg_right (charge_pos hb).le) (i+1)
  have hf : fee (i+1) ≤ fee i := by
    refine one_div_le_one_div_of_le (by
      have := base_pos i
      positivity : 0 < 1024 * base i ^ 2) ?_
    rw [base_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_pos _).le
      (le_add_of_nonneg_right zero_le_one) _) (by norm_num)
  have hh := h.trans (mul_le_mul (div_le_div_of_nonneg_right hf (by norm_num))
    (bar_adjacent hd.1 i).2 (bar_pos hd.1 _).le (by have := fee_pos i; positivity))
  linarith only [hh,mul_le_mul_of_nonneg_right (budget_short hb hd i) (bar_pos hd.1 i).le,
    mul_pos (fee_pos i) (bar_pos hd.1 i)]

theorem gap_power (hb : 0 < β) : gap β ≤ (2:ℝ)^β - 1 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (half_le_self hb.le)
  refine le_trans ?_ (sub_le_sub_right h 1)
  unfold gap
  have hp : (0:ℝ) < 2^(β/2) := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [sub_mul,inv_mul_cancel₀ hp.ne']
  linarith only [sq_nonneg ((2:ℝ)^(β/2)-1)]

theorem Frame.clock_bound (p : Frame) (i : ℕ) (hi : i ≤ p.J) :
    (p.M i)^p.β * (span p.β + i) ≤ p.N^p.β * span p.β := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    rw [p.M_step hi,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (p.M_pos _).le] at h
    have hs : gap p.β * span p.β = 1024 := by
      rw [span,mul_div_cancel₀ _ (gap_pos p.hb).ne']
    have hspan := span_pos p.hb
    have hx := mul_le_mul_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) i) (gap_pos p.hb).le
    have hg := mul_le_mul_of_nonneg_right (gap_power p.hb)
      (show 0 ≤ span p.β + i by positivity)
    have hstep : span p.β + ((i+1 : ℕ) : ℝ) ≤ 2^p.β * (span p.β + i) := by
      rw [Nat.cast_succ]
      linarith only [hs,hx,hg]
    exact ((mul_le_mul_of_nonneg_left hstep
      (Real.rpow_pos_of_pos (p.M_pos (i+1)) p.β).le).trans_eq (by ring)).trans h

end DSQG.Ladder
