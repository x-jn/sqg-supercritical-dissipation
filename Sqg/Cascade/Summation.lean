/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A dyadic sum controlled by the critical Sobolev energy

Put q = 2β − 1. At each frequency of length r we dominate both sides
of the crossover N = r by the dyadic drop of r³ / (r^q + N^q).
The proof works for 1/2 < β ≤ 1 with an explicit constant.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

theorem critical_nonneg (β : ℝ) (a : Field) : 0 ≤ critical β a :=
  tsum_nonneg (fun k => mul_nonneg (Real.rpow_nonneg (radius_nonneg k) _) (sq_nonneg _))

theorem Summation.critical_series_gt_half {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1)
    {a : Field} (ha : Rapid a) :
    Summable (fun k => radius k ^ (4 - 2*β) * ‖a k‖^2) := by
  apply ha.energy_series (m := 3) (w := fun k => radius k ^ (4 - 2*β))
  intro k
  have hr := radius_nonneg k
  rw [abs_of_nonneg (Real.rpow_nonneg hr _)]
  calc
    _ ≤ (1 + radius k)^(4 - 2*β) :=
      Real.rpow_le_rpow hr (le_add_of_nonneg_left zero_le_one) (by linarith)
    _ ≤ (1 + radius k)^((3:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hr) (by norm_num; linarith)
    _ = _ := Real.rpow_natCast _ _

theorem critical_series {β : ℝ} (hb : 3/4 ≤ β) (hu : β ≤ 1) {a : Field} (ha : Rapid a) :
    Summable (fun k => radius k ^ (4 - 2*β) * ‖a k‖^2) :=
  Summation.critical_series_gt_half (by linarith) hu ha

namespace Summation

private def potential (q r N : ℝ) : ℝ := r^3 / (r^q + N^q)

private lemma potential_le {q r : ℝ} (hr : 0 ≤ r) : potential q r 1 ≤ r^(3-q) := by
  rcases hr.eq_or_lt with hz | hp
  · rw [potential, ← hz]
    simp only [zero_pow (by decide : 3 ≠ 0), zero_div]
    positivity
  · rw [potential, Real.rpow_sub hp, Real.rpow_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_right (by positivity))

private lemma drop {q r N : ℝ} (hr : 0 ≤ r) (hN : 0 < N) :
    potential q r N - potential q r (2*N) =
      r^3 * ((2:ℝ)^q - 1) * N^q / ((r^q + N^q) * (r^q + (2:ℝ)^q * N^q)) := by
  unfold potential
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN.le]
  field_simp
  ring

private lemma denominator {q r N : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hr : 0 ≤ r) (hN : 0 < N) :
    min r N ^ 3 * ((r^q + N^q) * (r^q + (2:ℝ)^q * N^q)) ≤
      6 * r^3 * (N^q)^2 := by
  have htwo : (2:ℝ)^q ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hu
  have h₂ := mul_le_mul_of_nonneg_right htwo (by positivity : 0 ≤ N^q)
  rcases le_total r N with h | h
  · have hpow := Real.rpow_le_rpow hr h hq.le
    rw [min_eq_left h]
    calc
      _ ≤ r^3 * (2 * N^q * (3 * N^q)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  · have hp := hN.trans_le h
    have hpow := Real.rpow_le_rpow hN.le h hq.le
    have hcross : N * r^q ≤ r * N^q := by
      have hmono := Real.rpow_le_rpow hN.le h (sub_nonneg.mpr hu)
      rw [Real.rpow_sub hN, Real.rpow_sub hp, Real.rpow_one, Real.rpow_one,
        div_le_div_iff₀ (by positivity) (by positivity)] at hmono
      exact hmono
    rw [min_eq_right h]
    calc
      _ ≤ N^3 * (2 * r^q * (3 * r^q)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)
      _ = 6 * N * (N * r^q)^2 := by ring
      _ ≤ 6 * r * (r * N^q)^2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hcross 2)
          (by positivity) (by positivity)
      _ = _ := by ring

private lemma step {q r N : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hr : 0 ≤ r) (hN : 0 < N) :
    min r N ^ 3 / N^q ≤ 6 / ((2:ℝ)^q - 1) * (potential q r N - potential q r (2*N)) := by
  have ht : 0 < (2:ℝ)^q - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq)
  rw [drop hr hN]
  calc
    _ ≤ 6 * r^3 * N^q / ((r^q + N^q) * (r^q + (2:ℝ)^q * N^q)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (denominator hq hu hr hN).trans_eq (by ring)
    _ = _ := by field_simp

private lemma pointwise {q r : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hr : 0 ≤ r) (s : Finset ℕ) :
    ∑ j ∈ s, min r ((2:ℝ)^j) ^ 3 / ((2:ℝ)^j)^q ≤
      6 / ((2:ℝ)^q - 1) * r^(3-q) := by
  obtain ⟨n, hs⟩ := s.exists_nat_subset_range
  let P := fun j : ℕ => potential q r ((2:ℝ)^j)
  have ht : 0 < (2:ℝ)^q - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq)
  have hp : 0 ≤ P n := by unfold P potential; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range n, min r ((2:ℝ)^j) ^ 3 / ((2:ℝ)^j)^q :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range n, 6 / ((2:ℝ)^q - 1) * (P j - P (j+1)) := by
      apply Finset.sum_le_sum
      intro j _
      unfold P
      rw [pow_succ' (2:ℝ) j]
      exact step hq hu hr (by positivity)
    _ = 6 / ((2:ℝ)^q - 1) * (P 0 - P n) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_self _ hp).trans (by simpa only [P, pow_zero] using potential_le (q := q) hr)

private lemma partial_series (β : ℝ) {a : Field} (ha : Rapid a) (s : Finset ℕ) :
    HasSum
      (fun k => ∑ j ∈ s, w ((2:ℝ)^j) k * ‖a k‖^2 / normScale β ((2:ℝ)^j))
      (∑ j ∈ s, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j)) := by
    refine hasSum_sum (f := fun j k => w ((2:ℝ)^j) k * ‖a k‖^2 /
      normScale β ((2:ℝ)^j)) ?_
    intro j _
    exact (Y_series ha (N := (2:ℝ)^j) (one_le_pow₀ (by norm_num))).hasSum.div_const _

end Summation

/-- A scale-independent dyadic estimate also valid below β = 3/4. -/
theorem Summation.critical_sum_gt_half {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1)
    {a : Field} (ha : Rapid a) (s : Finset ℕ) :
    ∑ j ∈ s, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j) ≤
      6 / ((2:ℝ)^(2*β-1) - 1) * critical β a := by
  have hs := Summation.partial_series β ha s
  refine hasSum_le ?_ hs ((Summation.critical_series_gt_half hb hu ha).hasSum.mul_left _)
  intro k
  have h := Summation.pointwise (q := 2*β-1) (by linarith) (by linarith)
    (radius_nonneg k) s
  rw [show 3 - (2*β-1) = 4 - 2*β by ring] at h
  calc
    _ = (∑ j ∈ s, min (radius k) ((2:ℝ)^j) ^ 3 / ((2:ℝ)^j)^(2*β-1)) * ‖a k‖^2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by unfold w normScale; ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

theorem critical_sum {β : ℝ} (hb : 3/4 ≤ β) (hu : β ≤ 1) {a : Field} (ha : Rapid a)
    (s : Finset ℕ) :
    ∑ j ∈ s, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j) ≤ 32 * critical β a := by
  have ht : 4 / 3 ≤ (2:ℝ)^(2*β-1) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1/2 ≤ 2*β-1))
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  refine (Summation.critical_sum_gt_half (by linarith) hu ha s).trans ?_
  apply mul_le_mul_of_nonneg_right _ (critical_nonneg β a)
  rw [div_le_iff₀ (by linarith)]
  linarith

namespace Summation

private lemma entry_nonneg (β : ℝ) (a : Field) (j : ℕ) :
    0 ≤ Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j) :=
  div_nonneg (Y_nonneg (one_le_pow₀ (by norm_num)) a) (by unfold normScale; positivity)

/-- The infinite dyadic sum is a convergent series. -/
theorem series {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1) {a : Field} (ha : Rapid a) :
    Summable (fun j : ℕ => Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j)) :=
  summable_of_sum_le (entry_nonneg β a) (critical_sum_gt_half hb hu ha)

private lemma capture {q r : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hr : 1 ≤ r)
    {n : ℕ} (hn : r ≤ (2:ℝ)^n) :
    ∃ j ∈ Finset.range (n+1),
      r^(3-q) ≤ 2 * (min r ((2:ℝ)^j) ^ 3 / ((2:ℝ)^j)^q) := by
  have hr' := zero_lt_one.trans_le hr
  have hstep (j : ℕ) (hl : r ≤ (2:ℝ)^j) (hh : (2:ℝ)^j ≤ 2*r) :
      r^(3-q) ≤ 2 * (min r ((2:ℝ)^j) ^ 3 / ((2:ℝ)^j)^q) := by
    have hden : ((2:ℝ)^j)^q ≤ 2 * r^q := by
      apply (Real.rpow_le_rpow (by positivity) hh hq.le).trans
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
          (Real.rpow_one _)) (by positivity)
    rw [min_eq_left hl, Real.rpow_sub hr', Real.rpow_ofNat, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hden (show 0 ≤ r^3 by positivity)).trans_eq (by ring)
  induction n with
  | zero => exact ⟨0, by simp, hstep 0 hn (by rw [pow_zero]; linarith)⟩
  | succ n ih =>
    by_cases h : r ≤ (2:ℝ)^n
    · obtain ⟨j, hj, hc⟩ := ih h
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hc⟩
    · exact ⟨n+1, Finset.mem_range.mpr (Nat.lt_succ_self _),
        hstep (n+1) hn (by rw [pow_succ' (2:ℝ) n]; linarith)⟩

/-- Conversely, one dyadic cutoff close to each nonzero Fourier mode
recovers its full critical weight up to a factor of two. -/
theorem equivalence {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1) {a : Field} (ha : Rapid a) :
    critical β a ≤ 2 * (∑' j : ℕ, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j)) ∧
    (∑' j : ℕ, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j)) ≤
      6 / ((2:ℝ)^(2*β-1) - 1) * critical β a := by
  have hs := series hb hu ha
  refine ⟨?_, hs.tsum_le_of_sum_le (critical_sum_gt_half hb hu ha)⟩
  apply (critical_series_gt_half hb hu ha).tsum_le_of_sum_le
  intro s
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ k ∈ s, radius k) (by norm_num : (1:ℝ) < 2)
  let J := Finset.range (n+1)
  have hsum := partial_series β ha J
  have hpos (k : Mode) (j : ℕ) :
      0 ≤ w ((2:ℝ)^j) k * ‖a k‖^2 / normScale β ((2:ℝ)^j) :=
    div_nonneg (mul_nonneg (w_nonneg (by positivity) _) (sq_nonneg _))
      (by unfold normScale; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum J (fun j _ => entry_nonneg β a j)) (by norm_num : (0:ℝ) ≤ 2))
  rw [← hsum.tsum_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum.summable.sum_le_tsum s
    (fun k _ => Finset.sum_nonneg (fun j _ => hpos k j))) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  by_cases hz : k = 0
  · subst k
    rw [radius_zero, Real.zero_rpow (by linarith : 4-2*β ≠ 0), zero_mul]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => hpos 0 j))
  have hr : radius k ≤ (2:ℝ)^n :=
    (Finset.single_le_sum (fun k _ => radius_nonneg k) hk).trans hn.le
  obtain ⟨j, hj, hc⟩ := capture (q := 2*β-1) (by linarith) (by linarith)
    (one_le_radius hz) hr
  rw [show 3 - (2*β-1) = 4 - 2*β by ring] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => hpos k i) hj) (by norm_num : (0:ℝ) ≤ 2))
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖a k‖)).trans_eq (by unfold w normScale; ring)

end Summation

end DSQG.Cascade
