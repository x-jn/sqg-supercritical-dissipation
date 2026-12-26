/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Low modes at a fixed positive exponent

The square shell of sup radius m has 8m modes. Bernoulli's inequality
bounds its contribution to the sum of |k|^(β−2) by
(8/β) (m^β − (m−1)^β). The resulting telescoping estimate works at
every real cutoff and gives a gradient constant of sqrt(8/β).
-/

@[expose] public section
noncomputable section
namespace DSQG.Power

private def square (n : ℕ) : Finset Mode :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

private lemma mem_square {n : ℕ} {k : Mode} : k ∈ square n ↔ inBox n k := by
  simp [square, inBox, abs_le]

private lemma card_square (n : ℕ) : (square n).card = (2*n+1)^2 := by
  have hc : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  rw [square, Finset.card_product, hc, sq]

private lemma square_succ (n : ℕ) : square n ⊆ square (n+1) := by
  intro k hk
  simp only [mem_square, inBox] at hk ⊢
  omega

private lemma increment {β x : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hx : 0 ≤ x) :
    β * ((x+1)^β / (x+1)) ≤ (x+1)^β - x^β := by
  have hp : 0 < x+1 := by positivity
  have h : -1 ≤ -(1 / (x+1)) :=
    neg_le_neg (div_le_one_of_le₀ (by linarith) hp.le)
  have hc := rpow_one_add_le_one_add_mul_self h hb.le hu
  rw [show (1 : ℝ) + -(1 / (x+1)) = x / (x+1) by field_simp; ring,
    Real.div_rpow hx hp.le, div_le_iff₀ (Real.rpow_pos_of_pos hp β)] at hc
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]

private lemma shell {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) (n : ℕ) :
    β * (∑ k ∈ square (n+1) \ square n, (radius k)^(β-2)) ≤
      8 * (((n : ℝ)+1)^β - (n : ℝ)^β) := by
  have hc : (square (n+1) \ square n).card = 8*(n+1) := by
    rw [Finset.card_sdiff_of_subset (square_succ n), card_square, card_square,
      show (2*(n+1)+1)^2 = 8*(n+1)+(2*n+1)^2 by ring, Nat.add_sub_cancel]
  have hrad (k : Mode) (hk : k ∈ square (n+1) \ square n) : (n : ℝ) + 1 ≤ radius k := by
    have h := (Finset.mem_sdiff.mp hk).2
    simp only [mem_square, inBox] at h
    have hbig : (n:ℤ) + 1 ≤ |k.1| ∨ (n:ℤ) + 1 ≤ |k.2| := by omega
    rcases hbig with h1 | h2
    · exact le_trans (by exact_mod_cast h1) (abs_fst_le_radius k)
    · exact le_trans (by exact_mod_cast h2) (abs_snd_le_radius k)
  have hp : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ ≤ β * (∑ _k ∈ square (n+1) \ square n, ((n : ℝ)+1)^(β-2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk =>
        Real.rpow_le_rpow_of_nonpos hp (hrad k hk) (by linarith))) hb.le
    _ = 8 * (β * (((n : ℝ)+1)^β / ((n : ℝ)+1))) := by
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      push_cast
      have he : ((n : ℝ)+1)^(β-2) * ((n : ℝ)+1) = ((n : ℝ)+1)^β / ((n : ℝ)+1) := by
        rw [← Real.rpow_add_one hp.ne', show β - 2 + 1 = β - 1 by ring, Real.rpow_sub_one hp.ne']
      rw [← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (increment hb hu (Nat.cast_nonneg n)) (by norm_num)

private lemma lattice {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) (n : ℕ) :
    β * (∑ k ∈ square n, (radius k)^(β-2)) ≤ 8 * (n : ℝ)^β := by
  induction n with
  | zero =>
    simp [square, radius, Real.zero_rpow hb.ne', Real.zero_rpow (by linarith : β-2 ≠ 0)]
  | succ n ih =>
    rw [← Finset.sum_sdiff (square_succ n), mul_add, Nat.cast_succ]
    exact (add_le_add (shell hb hu n) ih).trans_eq (by ring)

private lemma pointwise {β N : ℝ} (hN : 1 ≤ N) (a : Field) (k : Mode)
    (hv : 0 ≤ v β N k) :
    Cascade.low N k * ‖a k‖ ≤
      Real.sqrt ((radius k)^(β-2)) * Real.sqrt (N * (v β N k * ‖a k‖^2)) := by
  have hp := zero_lt_one.trans_le hN
  have hr := radius_nonneg k
  by_cases hk : radius k ≤ N
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Cascade.low, ite_eq_left hk, ← mul_assoc N, v, max_eq_right hk, mul_div_cancel₀ _ hp.ne',
      w, min_eq_left hk, ← mul_assoc, ← Real.rpow_add' hr (by linarith : β-2+(4-β) ≠ 0),
      show β - 2 + (4 - β) = 2 by ring, Real.rpow_two]
  · rw [Cascade.low, ite_eq_right hk, zero_mul]
    positivity

/-- The shell estimate yields a constant of order β^(-1/2) for all real cutoffs. -/
theorem Gradient.bound_sqrt {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {a : Field} (ha : Rapid a) :
    Cascade.grad N a ≤ Real.sqrt (8/β) * Real.sqrt (N^β * U β N a) := by
  have h₀ := zero_le_one.trans hN
  have hv := v_nonneg β h₀
  have hs := Z_series ha hb hu hN
  let n := ⌊N⌋.toNat
  have hfloor : (n : ℤ) = ⌊N⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr h₀)
  have hn : (n : ℝ) ≤ N := by
    simpa only [← hfloor, Int.cast_natCast] using Int.floor_le N
  have hbox (k : Mode) (hk : radius k ≤ N) : k ∈ square n := by
    rw [mem_square, inBox, hfloor]
    exact ⟨Int.le_floor.mpr (by simpa using (abs_fst_le_radius k).trans hk),
      Int.le_floor.mpr (by simpa using (abs_snd_le_radius k).trans hk)⟩
  have hx : ∑ k ∈ square n, (radius k)^(β-2) ≤ (8/β) * N^β := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm]
    exact (lattice hb hu n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) hn hb.le) (by norm_num))
  have hy : ∑ k ∈ square n, N * (v β N k * ‖a k‖^2) ≤ U β N a := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun k _ => mul_nonneg (hv k) (sq_nonneg _))) h₀
  have hc := Real.sum_sqrt_mul_sqrt_le (square n)
    (fun k => Real.rpow_nonneg (radius_nonneg k) (β-2))
    (fun k => mul_nonneg h₀ (mul_nonneg (hv k) (sq_nonneg ‖a k‖)))
  calc
    _ = ∑ k ∈ square n, Cascade.low N k * ‖a k‖ := by
      refine tsum_eq_sum (fun k hk => ?_)
      rw [Cascade.low, ite_eq_right (mt (hbox k) hk), zero_mul]
    _ ≤ _ := (Finset.sum_le_sum (fun k _ => pointwise hN a k (hv k))).trans hc
    _ ≤ Real.sqrt ((8/β) * N^β) * Real.sqrt (U β N a) :=
      mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 8 / β), Real.sqrt_mul (Real.rpow_nonneg h₀ β),
        mul_assoc]

private lemma constant_bound {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) :
    Real.sqrt (8/β) ≤ 64 / gap β := by
  have hg : 0 < gap β := div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hb)) zero_lt_two
  have hle : gap β ≤ β := by
    have h := rpow_one_add_le_one_add_mul_self (by norm_num : (-1:ℝ) ≤ 1) hb.le hu
    rw [one_add_one_eq_two, mul_one] at h
    unfold gap
    linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_le_div_iff₀ hb (by positivity : 0 < gap β ^ 2)]
  have hs : gap β ^ 2 ≤ gap β := by
    rw [sq]
    exact mul_le_of_le_one_right hg.le (hle.trans hu)
  linarith

/-- Version in terms of the dyadic gap used in the time-window estimates. -/
theorem grad_bound {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {a : Field} (ha : Rapid a) :
    Cascade.grad N a ≤ 64 / gap β * Real.sqrt (N^β * U β N a) :=
  (Gradient.bound_sqrt hb hu hN ha).trans
    (mul_le_mul_of_nonneg_right (constant_bound hb hu) (Real.sqrt_nonneg _))

end DSQG.Power
