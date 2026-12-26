/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Hill
public import Sqg.Adaptive.Basic

/-!
# Bounding the total cost by the observation

Weighted Cauchy–Schwarz controls the sum of the square roots. Each term
of the nested sum occurs once for every initial index at most its own,
so the same weighted estimate also controls the accumulated linear term.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder

variable (p : Frame) {δ : ℝ}

private theorem weight_small (hd : 0 < δ) (ho : observation p ≤ δ^2) :
    (∑ i ∈ Finset.Icc 0 p.J, base i ^ 2 * hill p δ i) ≤ 8 * δ^2 := by
  linarith only [hill_weight p hd, ho]

theorem hill_sqrt (hd : 0 < δ) (ho : observation p ≤ δ^2) :
    (∑ i ∈ Finset.Icc 0 p.J, Real.sqrt (hill p δ i)) ≤ 3 * δ := by
  have hn (i : ℕ) (hi : i ∈ Finset.Icc 0 p.J) : 0 ≤ hill p δ i :=
    ((hill_regular p hd).1 i (Finset.mem_Icc.mp hi).2).le
  have hw (i : ℕ) (hi : i ∈ Finset.Icc 0 p.J) : 0 ≤ base i ^ 2 * hill p δ i :=
    mul_nonneg (sq_nonneg _) (hn i hi)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ i ∈ Finset.Icc 0 p.J, 1 / base i ^ 2) *
        ∑ i ∈ Finset.Icc 0 p.J, base i ^ 2 * hill p δ i := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => by positivity) hw ?_
      intro i hi
      rw [Real.sq_sqrt (hn i hi), ← mul_assoc,
        div_mul_cancel₀ _ (sq_pos_of_pos (base_pos i)).ne', one_mul]
    _ ≤ 1 * (8 * δ^2) :=
      mul_le_mul (invsq p.J) (weight_small p hd ho) (Finset.sum_nonneg hw) zero_le_one
    _ ≤ (3 * δ)^2 := by linarith only [sq_nonneg δ]

private theorem count_indices (J : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 0 J, ∑ i ∈ Finset.Ico m J, f i) =
      ∑ i ∈ Finset.Ico 0 J, ((i:ℝ)+1) * f i := by
  have h (m i : ℕ) : m ∈ Finset.Icc 0 J ∧ i ∈ Finset.Ico m J ↔
      m ∈ Finset.Icc 0 i ∧ i ∈ Finset.Ico 0 J := by
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [Finset.sum_comm' (s := Finset.Icc 0 J) (t := fun m => Finset.Ico m J)
    (s' := fun i => Finset.Icc 0 i) (t' := Finset.Ico 0 J) (f := fun _ i => f i) h]
  simp [nsmul_eq_mul]

private theorem total_tail (hd : 0 < δ) (ho : observation p ≤ δ^2) :
    (∑ m ∈ Finset.Icc 0 p.J, ∑ i ∈ Finset.Ico m p.J,
      ((i:ℝ)+1) * hill p δ i) ≤ 8 * δ^2 := by
  have hr := (hill_regular p hd).1
  rw [count_indices]
  calc
    _ ≤ ∑ i ∈ Finset.Ico 0 p.J, base i ^ 2 * hill p δ i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hb : (i:ℝ)+1 ≤ base i := by unfold base; linarith
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _)
        (hr i (Finset.mem_Ico.mp hi).2.le).le
    _ ≤ ∑ i ∈ Finset.Icc 0 p.J, base i ^ 2 * hill p δ i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
        (fun i hi _ => mul_nonneg (sq_nonneg _) (hr i (Finset.mem_Icc.mp hi).2).le)
    _ ≤ 8 * δ^2 := weight_small p hd ho

theorem hill_cost (hd : 0 < δ) (ho : observation p ≤ δ^2) :
    (∑ i ∈ Finset.Icc 0 p.J, cost p (hill p δ) i) ≤
      3 * ampl * δ + 8 * toll p.β * δ^2 := by
  unfold cost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (hill_sqrt p hd ho) ampl_pos.le).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left (total_tail p hd ho) (toll_pos p.hb).le).trans_eq (by ring))

end DSQG.Adaptive
