/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs

/-!
# Parameters for the sequence of actual threshold times
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder
open Cascade.Wide

variable {δ ε β : ℝ}

theorem base_ge (i : ℕ) : 16 ≤ base i := by
  unfold base; exact le_add_of_nonneg_left (by positivity)

theorem base_one (i : ℕ) : 1 ≤ base i := by linarith only [base_ge i]

theorem base_pos (i : ℕ) : 0 < base i := zero_lt_one.trans_le (base_one i)

theorem base_succ (i : ℕ) : base (i+1) = base i + 1 := by
  unfold base; push_cast; ring

theorem span_ge (hb : 0 < β) : 1 ≤ span β := by
  rw [span,le_div_iff₀ (gap_pos hb)]
  linarith only [gap_le β]

theorem bar_pos (hd : 0 < δ) (i : ℕ) : 0 < bar δ i :=
  pow_pos (div_pos hd (pow_pos (base_pos _) _)) _

theorem bar_eq (δ : ℝ) (i : ℕ) : bar δ i = δ^2 / base i^8 := by
  rw [bar,div_pow,← pow_mul]

theorem bar_le (_hd : 0 < δ) (i : ℕ) : bar δ i ≤ δ^2 := by
  rw [bar_eq]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (base_one _))

theorem bar_adjacent (hd : 0 < δ) (i : ℕ) :
    bar δ i / 2 < bar δ (i+1) ∧ bar δ (i+1) ≤ bar δ i := by
  have hx := base_pos i
  have hy := base_pos (i+1)
  rw [bar_eq,bar_eq,div_div]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have ht : base (i+1) ≤ 17/16 * base i := by
      rw [base_succ]; linarith only [base_ge i]
    have hs := pow_le_pow_left₀ hy.le ht 8
    rw [mul_pow] at hs
    have ht' : base (i+1)^8 < base i^8*2 := by
      linarith only [hs,pow_pos hx 8]
    nlinarith only [mul_lt_mul_of_pos_left ht' (pow_pos hd 2)]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hx.le (by rw [base_succ]; linarith) _)

theorem fee_pos (i : ℕ) : 0 < fee i := by
  have := base_pos i
  unfold fee; positivity

theorem fee_le (i : ℕ) : fee i ≤ 1/1024 := by
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (base_one i)))

theorem budget_pos (hd : 0 < δ) (i : ℕ) : 0 < budget δ i :=
  div_pos (mul_pos (by norm_num) hd) (pow_pos (base_pos _) _)

theorem small_exists (hb : 0 < β) : ∃ δ, small β δ := by
  have hs := slack_pos hb
  have ht := span_pos hb
  let c := (2:ℝ)^40 * span β * Real.exp (2 * span β)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (slack β) c⁻¹,lt_min hs (by positivity),min_le_left _ _,?_⟩
  have h := mul_le_mul_of_nonneg_right (min_le_right (slack β) c⁻¹) hc.le
  rw [inv_mul_cancel₀ hc.ne'] at h
  refine le_trans ?_ h
  unfold c
  exact le_of_eq (by ring)

theorem budget_short (hb : 0 < β) (hd : small β δ) (i : ℕ) :
    Real.exp (2 * span β) * (2 * budget δ i * (span β + i)) ≤ fee i / 2 := by
  have hs := span_ge hb
  have hx := base_pos i
  have ht := hd.1
  have h : span β + i ≤ span β * base i := by
    unfold base
    nlinarith only [hs,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) i)]
  have ha := budget_pos hd.1 i
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2 * budget δ i by positivity)) (Real.exp_pos _).le).trans ?_
  rw [budget,fee]
  field_simp
  linarith only [hd.2.2]

theorem budget_le (hb : 0 < β) (hd : small β δ) (i : ℕ) : budget δ i ≤ fee i := by
  have he := Real.one_le_exp (by linarith only [span_ge hb] : 0 ≤ 2 * span β)
  have h := le_mul_of_one_le_left (show 0 ≤ 2 * budget δ i * (span β+i) by
    have := budget_pos hd.1 i
    have := span_pos hb
    positivity) he
  have hl : 1 ≤ span β + i := (span_ge hb).trans (le_add_of_nonneg_right (by positivity))
  linarith only [le_mul_of_one_le_right (budget_pos hd.1 i).le hl,
    h,budget_short hb hd i,fee_pos i]

theorem unitCost_ge (hb : 0 < β) : 1 ≤ unitCost β := by
  have h : 1 ≤ (degree β + 3 : ℝ) ^ β⁻¹ :=
    Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α:=ℝ) (degree β)]) (by positivity)
  unfold unitCost
  linarith only [h]

theorem ratio_large (hb : 0 < β) (i : ℕ) :
    32 * unitCost β < ratio β i := by
  have h := base_pos i
  have he := Real.one_le_exp (by positivity : 0 ≤ 1 / base i)
  have hu := unitCost_ge hb
  unfold ratio
  linarith only [hu,mul_le_mul_of_nonneg_left he (zero_le_one.trans hu)]

theorem ratio_ge (hb : 0 < β) (i : ℕ) : 1 ≤ ratio β i := by
  linarith only [ratio_large hb i, unitCost_ge hb]

theorem ratio_step (hb : 0 < β) (hd : small β δ) (i : ℕ) :
    ratio β (i+1) * Real.exp (2 * budget δ (i+1)) * (1 + 32 * fee i) ≤ ratio β i := by
  have hi := base_pos i
  have hj := base_pos (i+1)
  have hdec : fee (i+1) ≤ fee i := by
    refine one_div_le_one_div_of_le (by positivity : 0 < 1024 * base i^2) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le
      (by rw [base_succ]; linarith) _) (by norm_num)
  have hx : 1 / base (i+1) + 34 * fee i ≤ 1 / base i := by
    rw [fee,base_succ]
    field_simp
    linarith only [base_ge i]
  have ht : 1 / base (i+1) + 2 * budget δ (i+1) + 32 * fee i ≤ 1 / base i := by
    linarith only [hx,hdec,budget_le hb hd (i+1)]
  have hr := ratio_ge hb (i+1)
  refine (mul_le_mul_of_nonneg_left (show 1 + 32 * fee i ≤ Real.exp (32 * fee i) by
      rw [add_comm]; exact Real.add_one_le_exp _)
    (mul_nonneg (zero_le_one.trans hr) (Real.exp_pos _).le)).trans ?_
  have hu := unitCost_ge hb
  rw [ratio,ratio,mul_assoc, mul_assoc (64 * unitCost β),← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht]))
    (by linarith only [hu])

end DSQG.Ladder
