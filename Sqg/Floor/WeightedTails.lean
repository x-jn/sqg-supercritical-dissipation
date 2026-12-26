/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Weighted
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Arbitrary decreasing dyadic weights

Test the cutoff M = 2^j with the weight at index 5j. Below M^5 the actual
frequency then carries at least this much weight. Above M^5 the coefficient
of U is at most M^4 / r ≤ 1 / M, so the total error only costs twice the
mass times the largest weight. No regularity of the decreasing sequence
beyond monotonicity is needed.
-/

@[expose] public section
noncomputable section
namespace DSQG.Floor.Weighted
open Cascade

theorem exists_scale (k : Mode) : ∃ j : ℕ, radius k < Endpoint.scale j :=
  pow_unbounded_of_one_lt _ (by norm_num : (1:ℝ) < 2)

/-- Dyadic shell index. The zero mode is assigned to index zero. -/
def band (k : Mode) : ℕ := Nat.find (exists_scale k) - 1

theorem band_spec {k : Mode} (hk : k ≠ 0) :
    Endpoint.scale (band k) ≤ radius k ∧ radius k < Endpoint.scale (band k + 1) := by
  have ht := Nat.find_spec (exists_scale k)
  have hpos : 0 < Nat.find (exists_scale k) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Endpoint.scale, pow_zero] at ht
    exact ht.not_ge (one_le_radius hk)
  unfold band
  rw [Nat.sub_add_cancel hpos]
  exact ⟨le_of_not_gt (Nat.find_min (exists_scale k) (by omega)), ht⟩

private lemma band_le {k : Mode} {j : ℕ} (hr : radius k < Endpoint.scale j) :
    band k ≤ j :=
  (Nat.sub_le _ 1).trans (Nat.find_min' (exists_scale k) hr)

/-- The weighted critical energy restricted to r < 2^J. -/
def truncated (β : ℝ) (b : ℕ → ℝ) (J : ℕ) (a : Field) : ℝ :=
  energy (fun k => (if radius k < Endpoint.scale J then b (band k) else 0) *
    radius k ^ (4-2*β)) a

variable {β A : ℝ} {b : ℕ → ℝ} {a : Field}

private lemma far (hb : 1/2 < β) (j : ℕ) {k : Mode}
    (hr : Endpoint.scale (5*j) ≤ radius k) :
    Endpoint.scale j * v (Endpoint.scale j) k / normScale β (Endpoint.scale j) ≤
      ((1:ℝ)/2)^j := by
  let M := Endpoint.scale j
  have hM : 1 ≤ M := Endpoint.scale_ge j
  have hp := zero_lt_one.trans_le hM
  have hm := hp.trans_le (le_max_right (radius k) M)
  have h₁ : 1 ≤ normScale β M := Real.one_le_rpow hM (by linarith)
  have h₂ : w M k ≤ M^3 :=
    pow_le_pow_left₀ (le_min (radius_nonneg k) hp.le) (min_le_right _ _) _
  have h₃ : M^5 ≤ max (radius k) M := by
    refine le_trans ?_ (hr.trans (le_max_left _ _))
    rw [Endpoint.scale, Nat.mul_comm, pow_mul]
    exact le_rfl
  calc
    _ ≤ M * v M k := div_le_self (mul_nonneg hp.le (v_nonneg hp.le _)) h₁
    _ ≤ 1 / M := by
      rw [v, ← mul_div_assoc, div_le_div_iff₀ hm hp, one_mul]
      calc
        _ ≤ M * M^3 * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hp.le) hp.le
        _ = M^5 := by ring
        _ ≤ _ := h₃
    _ = _ := by rw [div_pow, one_pow]; rfl

private lemma near (β : ℝ) (j : ℕ) (k : Mode) :
    Endpoint.scale j * v (Endpoint.scale j) k / normScale β (Endpoint.scale j) ≤
      w (Endpoint.scale j) k / normScale β (Endpoint.scale j) := by
  have hp := zero_lt_one.trans_le (Endpoint.scale_ge j)
  have hm := hp.trans_le (le_max_right (radius k) _)
  apply div_le_div_of_nonneg_right _ (norm_pos β hp).le
  rw [v, ← mul_div_assoc, div_le_iff₀ hm, mul_comm (w _ _)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (w_nonneg hp.le _)

private lemma pointwise_tail (hb : 1/2 < β) (hu : β ≤ 1) (h0 : ∀ j, 0 ≤ b j)
    (hm : Antitone b) (s : Finset ℕ) (k : Mode) {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ j ∈ s, radius k < Endpoint.scale (5*j) → b (5*j) ≤ d) :
    ∑ j ∈ s, Endpoint.scale j * v (Endpoint.scale j) k / normScale β (Endpoint.scale j) *
      b (5*j) ≤
      6 / ((2:ℝ)^(2*β-1) - 1) * (d * radius k ^ (4-2*β)) + 2 * b 0 := by
  have hg : ∑ j ∈ s, ((1:ℝ)/2)^j ≤ 2 :=
    (summable_geometric_two.sum_le_tsum s (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  calc
    _ ≤ ∑ j ∈ s, (w (Endpoint.scale j) k / normScale β (Endpoint.scale j) * d +
        ((1:ℝ)/2)^j * b 0) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hp := zero_lt_one.trans_le (Endpoint.scale_ge j)
      have hw := div_nonneg (w_nonneg hp.le k) (norm_pos β hp).le
      rcases lt_or_ge (radius k) (Endpoint.scale (5*j)) with h | h
      · exact (mul_le_mul (near β j k) (hl j hj h) (h0 _) hw).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (h0 0)))
      · exact (mul_le_mul (far hb j h) (hm (Nat.zero_le _)) (h0 _) (by positivity)).trans
          (le_add_of_nonneg_left (mul_nonneg hw hd))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_right (scalar hb hu k s) hd).trans_eq (by ring))
        (mul_le_mul_of_nonneg_right hg (h0 _))

private lemma compare (hb : 1/2 < β) (hu : β ≤ 1) (h0 : ∀ j, 0 ≤ b j)
    (hm : Antitone b) (ha : Summable (fun k => ‖a k‖^2))
    (s : Finset ℕ) {d : Mode → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hl : ∀ j ∈ s, ∀ k, radius k < Endpoint.scale (5*j) → b (5*j) ≤ d k)
    (hw : Summable (fun k => d k * radius k ^ (4-2*β) * ‖a k‖^2)) :
    ∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) * b (5*j) ≤
      6 / ((2:ℝ)^(2*β-1) - 1) * energy (fun k => d k * radius k ^ (4-2*β)) a +
        2 * b 0 * mass a := by
  have hm' : HasSum (fun k => ‖a k‖^2) (mass a) := by simpa [mass, energy] using ha.hasSum
  have hs : HasSum (fun k => ∑ j ∈ s, Endpoint.scale j * (v (Endpoint.scale j) k * ‖a k‖^2) /
      normScale β (Endpoint.scale j) * b (5*j))
      (∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) * b (5*j)) := by
    refine hasSum_sum (f := fun j k => Endpoint.scale j * (v (Endpoint.scale j) k * ‖a k‖^2) /
      normScale β (Endpoint.scale j) * b (5*j)) ?_
    intro j _
    exact (((Cascade.Quotient.Z_sum_l2 (Endpoint.scale_ge j) ha).mul_left _).div_const _).mul_right _
  refine hasSum_le ?_ hs ((hw.hasSum.mul_left _).add (hm'.mul_left _))
  intro k
  have hk := pointwise_tail hb hu h0 hm s k (hd k) (fun j hj => hl j hj k)
  calc
    _ = (∑ j ∈ s, Endpoint.scale j * v (Endpoint.scale j) k /
        normScale β (Endpoint.scale j) * b (5*j)) * ‖a k‖^2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans_eq (by ring)

/-- All contributing scales satisfy 5j ≤ J. No information about the
weighted critical norm above 2^J is needed. -/
theorem lower_truncated (hb : 1/2 < β) (hu : β ≤ 1) (h0 : ∀ j, 0 ≤ b j)
    (hm : Antitone b) (ha : Summable (fun k => ‖a k‖^2)) {J : ℕ}
    (s : Finset ℕ) (hJ : ∀ j ∈ s, 5*j ≤ J)
    (hf : ∀ j ∈ s, A * normScale β (Endpoint.scale j) ≤ U (Endpoint.scale j) a) :
    A * ∑ j ∈ s, b (5*j) ≤
      6 / ((2:ℝ)^(2*β-1) - 1) * truncated β b J a + 2 * b 0 * mass a := by
  let d := fun k => if radius k < Endpoint.scale J then b (band k) else 0
  have hd (k : Mode) : 0 ≤ d k := by unfold d; split <;> [apply h0; exact le_rfl]
  have hpos := zero_lt_one.trans_le (Endpoint.scale_ge J)
  have hs : Summable (fun k => d k * radius k ^ (4-2*β) * ‖a k‖^2) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (hd k) (Real.rpow_nonneg (radius_nonneg k) _))
        (sq_nonneg _)) ?_ (ha.mul_left (b 0 * Endpoint.scale J ^ (4-2*β)))
    intro k
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hk : radius k < Endpoint.scale J
    · rw [show d k = b (band k) by exact ite_eq_left hk]
      exact mul_le_mul (hm (Nat.zero_le _))
        (Real.rpow_le_rpow (radius_nonneg k) hk.le (by linarith))
        (Real.rpow_nonneg (radius_nonneg k) _) (h0 0)
    · rw [show d k = 0 by exact ite_eq_right hk, zero_mul]
      exact mul_nonneg (h0 0) (by positivity)
  have hl (j : ℕ) (hj : j ∈ s) (k : Mode) (hr : radius k < Endpoint.scale (5*j)) :
      b (5*j) ≤ d k := by
    have hle : Endpoint.scale (5*j) ≤ Endpoint.scale J :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hJ j hj)
    unfold d
    rw [ite_eq_left (hr.trans_le hle)]
    exact hm (band_le hr)
  refine le_trans ?_ (compare hb hu h0 hm ha s hd hl hs)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right ?_ (h0 _))
  exact (le_div_iff₀ (norm_pos β (zero_lt_one.trans_le (Endpoint.scale_ge j)))).mpr (hf j hj)

/-- A fixed integer subsampling keeps every nonnegative nonincreasing
nonsummable sequence nonsummable. Here only stride five is needed. -/
theorem stride_five (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b) :
    ¬ Summable (fun j : ℕ => b (5*j)) := by
  intro hs
  have hblock (n : ℕ) :
      ∑ j ∈ Finset.range (5*n), b j ≤ 5 * ∑ j ∈ Finset.range n, b (5*j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add,
        Finset.sum_range_succ (fun j => b (5*j)) n, mul_add]
      apply add_le_add ih
      calc
        _ ≤ ∑ _j ∈ Finset.range 5, b (5*n) :=
          Finset.sum_le_sum (fun j _ => hm (Nat.le_add_right _ _))
        _ = _ := by simp
  apply hdiv
  refine summable_of_sum_range_le (c := 5 * (∑' j : ℕ, b (5*j))) h0 (fun n => ?_)
  refine le_trans ?_ ((hblock n).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun j _ => h0 _)) (by norm_num)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => h0 _)

/-- Any limiting field with a positive floor fails every critical weighted
summability test with nonnegative nonincreasing divergent weights. -/
theorem obstruction_monotone (hb : 1/2 < β) (hu : β ≤ 1) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b)
    (ha : Summable (fun k => ‖a k‖^2)) (i : ℕ)
    (hf : ∀ j, i ≤ j → A * normScale β (Endpoint.scale j) ≤ U (Endpoint.scale j) a) :
    ¬ Summable (fun k => b (band k) * radius k ^ (4-2*β) * ‖a k‖^2) := by
  intro hw
  have hs : Summable (fun j : ℕ => U (Endpoint.scale j) a / normScale β (Endpoint.scale j) *
      b (5*j)) := by
    refine summable_of_sum_le (fun j => ?_) (fun s => compare hb hu h0 hm ha s
      (d := fun k => b (band k)) (fun k => h0 _) (fun j _ k hr => hm (band_le hr)) hw)
    have hM := Endpoint.scale_ge j
    exact mul_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans hM) (Z_nonneg hM a))
      (norm_pos β (zero_lt_one.trans_le hM)).le) (h0 _)
  apply stride_five h0 hm hdiv
  apply (summable_nat_add_iff i).mp
  refine Summable.of_nonneg_of_le (fun j => h0 _) ?_ ((summable_nat_add_iff i).mpr (hs.div_const A))
  intro j
  rw [le_div_iff₀ hA, mul_comm _ A]
  apply mul_le_mul_of_nonneg_right _ (h0 _)
  exact (le_div_iff₀ (norm_pos β (zero_lt_one.trans_le (Endpoint.scale_ge _)))).mpr
    (hf (j+i) (by omega))

end DSQG.Floor.Weighted
