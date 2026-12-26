/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs
import Sqg.Power.SumGeometric
import Mathlib.Tactic.FieldSimp

/-!
# A barrier determined by one observation

The diagonal term dominates both the fixed barrier and a multiple of
the observed square root. Convolution with the geometric kernel keeps
neighbouring barriers comparable and has uniformly bounded column sums.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder

/-- A uniform bound independent of how many cutoffs are used. -/
theorem invsq (J : ℕ) : (∑ i ∈ Finset.Icc 0 J, 1 / base i ^ 2) ≤ 1 := by
  have hset : Finset.Icc 0 J = Finset.range (J+1) := by
    ext i
    simp
  rw [hset]
  calc
    _ ≤ ∑ i ∈ Finset.range (J+1), (2 / base i - 2 / base (i+1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp := base_pos i
      rw [base_succ]
      field_simp
      linarith only [base_one i]
    _ = 2 / base 0 - 2 / base (J+1) := Finset.sum_range_sub' (fun i => 2 / base i) _
    _ ≤ 2 / base 0 := sub_le_self _ (div_nonneg (by norm_num) (base_pos _).le)
    _ ≤ 1 := by norm_num [base]

private def decay (i j : ℕ) : ℝ := (1/2 : ℝ) ^ (i-j + (j-i))

private theorem decay_sum (s : Finset ℕ) (j : ℕ) : ∑ i ∈ s, decay i j ≤ 4 := by
  have h := Power.Sum.kernel_sum (δ := 1) zero_lt_one j s
  have e (i : ℕ) : Power.Sum.kernel 1 j i = decay i j := by
    rw [Power.Sum.kernel_comm]
    simp [Power.Sum.kernel,Endpoint.scale,decay,one_div]
  simp_rw [e] at h
  exact h.trans_eq (by norm_num [Power.Sum.cost])

private theorem decay_step (i j : ℕ) :
    decay i j ≤ 2 * decay (i+1) j ∧ decay (i+1) j ≤ 2 * decay i j := by
  have aux (m n : ℕ) (hn : n ≤ m+1) : (1/2 : ℝ)^m ≤ 2 * (1/2 : ℝ)^n := by
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn
    rw [pow_succ] at h
    linarith only [h]
  unfold decay
  exact ⟨aux _ _ (by omega), aux _ _ (by omega)⟩

private def input (p : Frame) (δ : ℝ) (j : ℕ) : ℝ :=
  base j ^ 2 * bar δ j + base j * Real.sqrt (p.h j 0)

variable (p : Frame) {δ : ℝ}

private theorem input_nn (hd : 0 < δ) (j : ℕ) : 0 ≤ input p δ j :=
  add_nonneg (mul_nonneg (sq_nonneg _) (bar_pos hd j).le)
    (mul_nonneg (base_pos j).le (Real.sqrt_nonneg _))

private theorem product (δ : ℝ) (i : ℕ) :
    base i ^ 2 * hill p δ i = ∑ j ∈ Finset.Icc 0 p.J, decay i j * input p δ j :=
  mul_div_cancel₀ _ (sq_pos_of_pos (base_pos i)).ne'

private theorem diagonal (hd : 0 < δ) (i : ℕ) (hi : i ≤ p.J) :
    input p δ i ≤ base i ^ 2 * hill p δ i := by
  rw [product]
  have h := Finset.single_le_sum (f := fun j => decay i j * input p δ j)
    (fun j _ => mul_nonneg (by unfold decay; positivity) (input_nn p hd j))
    (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩)
  simpa [decay] using h

theorem hill_bar (hd : 0 < δ) (i : ℕ) (hi : i ≤ p.J) :
    bar δ i ≤ hill p δ i := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (base_pos i))
  exact (le_add_of_nonneg_right
    (mul_nonneg (base_pos i).le (Real.sqrt_nonneg _))).trans (diagonal p hd i hi)

private theorem compare (hd : 0 < δ) {i j : ℕ} (h : ∀ k, decay i k ≤ 2 * decay j k) :
    base i ^ 2 * hill p δ i ≤ 2 * (base j ^ 2 * hill p δ j) := by
  rw [product, product, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_right (h k) (input_nn p hd k)).trans_eq (mul_assoc _ _ _)

theorem hill_regular (hd : 0 < δ) : regular p (hill p δ) := by
  have hp (i : ℕ) (hi : i ≤ p.J) := (bar_pos hd i).trans_le (hill_bar p hd i hi)
  refine ⟨hp, fun i hi => ?_⟩
  have hn := (hp (i+1) hi).le
  have h₁ : base (i+1)^2 ≤ 2 * base i^2 := by
    rw [base_succ]
    linarith only [sq_nonneg (base i - 2), base_ge i]
  have h₂ : base i ^ 2 ≤ base (i+1)^2 :=
    pow_le_pow_left₀ (base_pos i).le (by rw [base_succ]; linarith) 2
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (base_pos i))
    linarith only [compare p hd (fun k => (decay_step i k).1), mul_le_mul_of_nonneg_right h₁ hn]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (base_pos i))
    linarith only [compare p hd (fun k => (decay_step i k).2), mul_le_mul_of_nonneg_right h₂ hn]

private theorem weighted_bar (δ : ℝ) (i : ℕ) :
    base i ^ 2 * bar δ i ≤ δ^2 * (1 / base i ^ 2) := by
  have hp := base_pos i
  calc
    _ = δ^2 / base i ^ 6 := by rw [bar_eq]; field_simp
    _ ≤ δ^2 / base i ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp)
      (pow_le_pow_right₀ (base_one i) (by decide : 2 ≤ 6))
    _ = _ := by rw [← mul_div_assoc, mul_one]

private theorem input_sum (δ : ℝ) :
    (∑ j ∈ Finset.Icc 0 p.J, input p δ j) ≤ δ^2 + observation p := by
  unfold input
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.Icc 0 p.J, δ^2 * (1 / base j ^ 2) :=
      Finset.sum_le_sum fun j _ => weighted_bar δ j
    _ ≤ δ^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (invsq _)

/-- The weighted total costs at most four times the unsmoothed input. -/
theorem hill_weight (hd : 0 < δ) :
    (∑ i ∈ Finset.Icc 0 p.J, base i ^ 2 * hill p δ i) ≤ 4 * (δ^2 + observation p) := by
  simp_rw [product]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 0 p.J, 4 * input p δ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (decay_sum _ j) (input_nn p hd j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (input_sum p δ) (by norm_num)

/-- No division by the observed moment is needed. The estimate includes
vanishing observations at individual indices. -/
theorem hill_init (hd : 0 < δ) :
    (∑ i ∈ Finset.Icc 0 p.J, p.h i 0 / hill p δ i) ≤ observation p := by
  unfold observation
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Finset.mem_Icc.mp hi).2
  have hp := (hill_regular p hd).1 i hi'
  have h : base i * Real.sqrt (p.h i 0) ≤ base i ^ 2 * hill p δ i :=
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (bar_pos hd i).le)).trans
      (diagonal p hd i hi')
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ (base_pos i)
  calc
    _ = Real.sqrt (p.h i 0) * (base i * Real.sqrt (p.h i 0)) := by
      rw [mul_left_comm, ← sq, Real.sq_sqrt (p.h_nn i 0)]
    _ ≤ Real.sqrt (p.h i 0) * (base i ^ 2 * hill p δ i) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by ring

end DSQG.Adaptive
