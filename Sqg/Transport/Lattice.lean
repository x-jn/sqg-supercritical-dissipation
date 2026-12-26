/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Resolvent
public import Sqg.Balances
import Mathlib.Tactic.FieldSimp

/-!
# Scale-dependent bounds for the elliptic resolvent

The squared symbol of the normalized resolvent on the nonzero lattice is
summable with sum at most 256 times the parameter. The estimate keeps
the correct high-frequency power and uses an elementary telescoping
bound in each coordinate.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Filter Topology

variable {r t : ℝ} {a : Field}

private def rowBound (r : ℝ) (n : ℤ) : ℝ := ((r + |(n : ℝ)|)^2)⁻¹

private theorem rowBound_nonneg (r : ℝ) (n : ℤ) : 0 ≤ rowBound r n :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem rowBound_nat (hr : 1 ≤ r) (N : ℕ) :
    ∑ n ∈ Finset.range N, rowBound r n ≤ 2/r - 2/(r + N) := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : rowBound r n ≤ 2/(r + n) - 2/(r + n + 1) := by
      rw [rowBound, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      have h := hr.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
      field_simp
      linarith
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith only [ih, hstep]

private theorem rowBound_sum (hr : 1 ≤ r) :
    Summable (rowBound r) ∧ ∑' n, rowBound r n ≤ 4/r := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hn := fun n : ℕ => (rowBound_nat hr n).trans (sub_le_self _ (by positivity))
  have hs := summable_of_sum_range_le (fun n : ℕ => rowBound_nonneg r n) hn
  have hneg : Summable (fun n : ℕ => rowBound r (-n)) := by
    simpa only [rowBound, Int.cast_neg, abs_neg] using hs
  have hi := Summable.of_nat_of_neg (f := rowBound r) hs hneg
  have he : ∑' n : ℕ, rowBound r (-n) = ∑' n : ℕ, rowBound r n := by
    simp only [rowBound, Int.cast_neg, abs_neg]
  have hg := hi.hasSum.nat_add_neg.unique (hs.hasSum.add hneg.hasSum)
  rw [he] at hg
  exact ⟨hi, by
    rw [show 4/r = 2/r + 2/r by ring]
    linarith only [hg, hs.tsum_le_of_sum_range_le hn, rowBound_nonneg r 0]⟩

/-- The symbol of t(t+Λ²)⁻¹ restricted to the mean-zero subspace. -/
def resSymbol (t : ℝ) (k : Mode) : ℝ :=
  if k = 0 then 0 else t / (t + radius k ^ 2)

private theorem rowBound_prod (ht : 0 < t) (k : Mode) (hk : k ≠ 0)
    (hr : r^2 = 1 + t) (hr' : 0 < r) :
    (t + radius k ^ 2)⁻¹ ^ 2 ≤ 16 * (rowBound r k.1 * rowBound r k.2) := by
  have h1 : 1 ≤ radius k ^ 2 := one_le_pow₀ (one_le_radius hk)
  have h2 (n : ℤ) (hn : |(n : ℝ)| ≤ radius k) :
      (r + |(n : ℝ)|)^2 ≤ 4 * (t + radius k ^ 2) := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) hn 2
    linarith only [sq_nonneg (r - |(n : ℝ)|), hr, h1, h3, ht]
  have hprod := mul_le_mul (h2 _ (abs_fst_le_radius k)) (h2 _ (abs_snd_le_radius k))
    (sq_nonneg _) (by positivity)
  rw [rowBound, rowBound, ← mul_inv, ← div_eq_mul_inv, inv_pow, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hprod]

theorem resSymbol_sq_sum (ht : 0 < t) :
    Summable (fun k => resSymbol t k ^ 2) ∧
    ∑' k, resSymbol t k ^ 2 ≤ 256 * t := by
  let r := Real.sqrt (1 + t)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have he : r^2 = 1 + t := Real.sq_sqrt (by positivity)
  obtain ⟨hs,hb⟩ := rowBound_sum hr
  have hprod := hs.mul_of_nonneg hs (rowBound_nonneg r) (rowBound_nonneg r)
  have hsum := hprod.mul_left (t^2 * 16)
  have hle (k : Mode) : resSymbol t k ^ 2 ≤
      t^2 * 16 * (rowBound r k.1 * rowBound r k.2) := by
    by_cases hk : k = 0
    · rw [resSymbol, ite_eq_left hk, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (mul_nonneg (rowBound_nonneg r _) (rowBound_nonneg r _))
    rw [resSymbol, ite_eq_right hk, div_eq_mul_inv, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rowBound_prod ht k hk he hr') (sq_nonneg t)
  have h := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hsum
  refine ⟨h, (h.tsum_le_tsum hle hsum).trans ?_⟩
  rw [tsum_mul_left, ← hs.tsum_mul_tsum hs hprod, ← pow_two]
  calc
    _ ≤ t^2 * 16 * (4/r)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tsum_nonneg (rowBound_nonneg r)) hb 2) (by positivity)
    _ ≤ _ := by
      rw [div_pow, he]
      field_simp
      linarith

end DSQG
