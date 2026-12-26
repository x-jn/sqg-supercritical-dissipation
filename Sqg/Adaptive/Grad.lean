/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Low-frequency gradients under variable bounds on the moments

Each annulus contributes at most a fixed multiple of the square root
of the normalized moment at its outer radius. A second summation
replaces the moments after the first by their adjacent differences.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder Cascade Cascade.Wide

private theorem first_closed {i J : ℕ} (hi : i ≤ J) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc i J, f j = f i + ∑ j ∈ Finset.Icc (i+1) J, f j := by
  have he : Finset.Icc i J = insert i (Finset.Icc (i+1) J) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp)]

private theorem lift_bound (p : Frame) (i : ℕ) {b : Field} (ha : Rapid b) :
    grad (p.M i) (lift (p.M i) b) ≤
      64 * (p.M i * (Real.sqrt (Z5 (p.M i) b / p.K^2) * p.K)) := by
  have hk := p.K_pos
  have hm := p.M_pos i
  have hg := Floor.grad_U (rapid_lift ha (p.M_ge i)) (p.M_ge i)
  rw [U_lift (p.M_ge i), U5] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (by norm_num))
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Z5_nonneg (p.M_ge i) b) (sq_nonneg _)),
    div_mul_cancel₀ _ (sq_pos_of_pos hk).ne']
  exact le_of_eq (by ring)

private theorem band_bound (p : Frame) {i : ℕ} (hi : i < p.J) {b : Field} (ha : Rapid b) :
    1024 * grad (p.M i) b / p.K ≤
      1024 * grad (p.M (i+1)) b / p.K + 131072 * Real.sqrt (Z5 (p.M i) b / p.K^2) := by
  have hg := lift_bound p i ha
  have hk := p.K_pos
  have hm := p.M_pos (i+1)
  rw [p.M_step hi] at hg ⊢
  have hinc := (grad_band ha (p.M_ge (i+1))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity)))
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinc (by norm_num : (0:ℝ) ≤ 1024)) hk.le).trans_eq ?_
  field_simp
  ring

theorem grad_sum (p : Frame) {i : ℕ} (hi : i ≤ p.J) {b : Field} (ha : Rapid b) :
    1024 * grad (p.M i) b / p.K ≤
      131072 * ∑ j ∈ Finset.Icc i p.J, Real.sqrt (Z5 (p.M j) b / p.K^2) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have hk := p.K_pos
    have hg := lift_bound p p.J ha
    rw [Finset.Icc_self, Finset.sum_singleton, p.M_last] at ⊢
    rw [p.M_last] at hg
    have h₀ : 1024 * grad 1 b / p.K ≤ 65536 * Real.sqrt (Z5 1 b / p.K^2) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((grad_initial ha).trans hg) (by norm_num : (0:ℝ) ≤ 1024)) hk.le).trans_eq ?_
      field_simp
      ring
    exact h₀.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  | of_succ i hi ih =>
    rw [first_closed hi.le, mul_add, add_comm]
    exact (band_bound p hi ha).trans (add_le_add ih le_rfl)

theorem grad_light (p : Frame) {B : Barrier} (hl : light p B) {i : ℕ} (hi : i ≤ p.J)
    {b : Field} (ha : Rapid b) (hh : ∀ j ∈ Set.Icc i p.J, Z5 (p.M j) b / p.K^2 ≤ B j) :
    1024 * grad (p.M i) b / p.K ≤ 1/32 := by
  have hsub : Finset.Icc i p.J ⊆ Finset.Icc 0 p.J :=
    fun j hj => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2⟩
  have hs : ∑ j ∈ Finset.Icc i p.J, Real.sqrt (Z5 (p.M j) b / p.K^2) ≤
      (1:ℝ)/33554432 := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc i p.J, Real.sqrt (B j) :=
        Finset.sum_le_sum (fun j hj => Real.sqrt_le_sqrt (hh j (Finset.mem_Icc.mp hj)))
      _ ≤ ∑ j ∈ Finset.Icc 0 p.J, Real.sqrt (B j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
      _ ≤ _ := hl.2.trans (min_le_right _ _)
  exact (grad_sum p hi ha).trans
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 131072)).trans (by norm_num))

private theorem first_half_open {i J : ℕ} (hi : i < J) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico i J, f j = f i + ∑ j ∈ Finset.Ico (i+1) J, f j := by
  have he : Finset.Ico i J = insert i (Finset.Ico (i+1) J) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_insert (by simp)]

private theorem sqrt_step (p : Frame) {i : ℕ} (hi : i < p.J)
    {z : ℝ} (hz : z ∈ Set.Icc 0 p.top) :
    Real.sqrt (p.h (i+1) z) ≤ Real.sqrt (p.diff i z) + Real.sqrt (p.h i z) / 4 := by
  have hd := p.diff_nonneg hi hz
  have hh := p.h_nn i z
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hd, div_pow, Real.sq_sqrt hh]
  have hc : 0 ≤ 2 * Real.sqrt (p.diff i z) * (Real.sqrt (p.h i z) / 4) := by positivity
  have he : p.diff i z = p.h (i+1) z - p.h i z / 32 := rfl
  linarith only [hc, he, hh]

private theorem sum_diff (p : Frame) {m : ℕ} (hm : m ≤ p.J)
    {z : ℝ} (hz : z ∈ Set.Icc 0 p.top) :
    ∑ j ∈ Finset.Icc m p.J, Real.sqrt (p.h j z) ≤
      4 * (Real.sqrt (p.h m z) + ∑ j ∈ Finset.Ico m p.J, Real.sqrt (p.diff j z)) := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)
  | of_succ i hi ih =>
    rw [first_closed hi.le, first_half_open hi]
    linarith only [ih, sqrt_step p hi hz, Real.sqrt_nonneg (p.h i z)]

theorem rate_diff (p : Frame) {m : ℕ} (hm : m ≤ p.J) {z : ℝ} (hz : z ∈ Set.Icc 0 p.top) :
    p.rate m z ≤ ampl *
      (Real.sqrt (p.h m z) + ∑ i ∈ Finset.Ico m p.J, Real.sqrt (p.diff i z)) := by
  refine (grad_sum p hm (p.path_datum hz).2).trans ?_
  exact (mul_le_mul_of_nonneg_left (sum_diff p hm hz) (by norm_num : (0:ℝ) ≤ 131072)).trans_eq
    (by rw [ampl]; ring)

end DSQG.Adaptive
