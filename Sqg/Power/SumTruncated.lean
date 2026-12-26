/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumKernel

/-!
# Observations with a finite upper cutoff

Test the moment at 2^j against the decreasing weight at index 5j. For
radii below 2^(5j) the true weight dominates it. At larger radii the
normalized multiplier is at most 2^(-β j). For any uniform mass bound
the latter loss can be absorbed once j is large enough.
-/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Endpoint (scale scale_ge)
open Floor.Weighted (band exists_scale truncated)

variable {β A M : ℝ} {b : ℕ → ℝ} {a : Field}

namespace Sum

theorem truncSeries (hu : β ≤ 1) (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b)
    (ha : Summable (fun k => ‖a k‖^2)) (J : ℕ) :
    HasSum (fun k => (if radius k < scale J then b (band k) else 0) *
      radius k ^ (4-2*β) * ‖a k‖^2) (truncated β b J a) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_
    (ha.mul_left (b 0 * scale J ^ (4-2*β))))
  · intro k
    apply mul_nonneg _ (sq_nonneg _)
    refine mul_nonneg ?_ (Real.rpow_nonneg (radius_nonneg _) _)
    split <;> [apply h0; exact le_rfl]
  intro k
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split
  · rename_i hk
    exact mul_le_mul (hm (Nat.zero_le _))
      (Real.rpow_le_rpow (radius_nonneg k) hk.le (by linarith))
      (Real.rpow_nonneg (radius_nonneg k) _) (h0 0)
  · rw [zero_mul]
    exact mul_nonneg (h0 0) (Real.rpow_nonneg (positive _).le _)

private theorem pointwise (hb : 0 < β) (hu : β ≤ 1) (h0 : ∀ j, 0 ≤ b j)
    (hm : Antitone b) {J : ℕ} (s : Finset ℕ) (hJ : ∀ j ∈ s, 5*j ≤ J) (k : Mode) :
    ∑ j ∈ s, scale j * v β (scale j) k / (scale j)^β * b (5*j) ≤
      sumFactor β * ((if radius k < scale J then b (band k) else 0) *
        radius k ^ (4-2*β)) +
      ∑ j ∈ s, 1 / (scale j)^β * b (5*j) := by
  let d := if radius k < scale J then b (band k) else 0
  have hd : 0 ≤ d := by unfold d; split <;> [apply h0; exact le_rfl]
  calc
    _ ≤ ∑ j ∈ s, (w β (scale j) k / (scale j)^β * d +
        1 / (scale j)^β * b (5*j)) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hp := Real.rpow_pos_of_pos (positive j) β
      have hw := div_nonneg (wpos β (positive j) k) hp.le
      rcases lt_or_ge (radius k) (scale (5*j)) with h | h
      · have hle : scale (5*j) ≤ scale J :=
          pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hJ j hj)
        have hweight : b (5*j) ≤ d := by
          unfold d
          rw [ite_eq_left (h.trans_le hle)]
          exact hm ((Nat.sub_le _ 1).trans (Nat.find_min' (exists_scale k) h))
        exact (mul_le_mul (near β j k) hweight (h0 _) hw).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (h0 _)))
      · exact (mul_le_mul_of_nonneg_right (far hb hu j h) (h0 _)).trans
          (le_add_of_nonneg_left (mul_nonneg hw hd))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      refine add_le_add_left ?_ _
      exact (mul_le_mul_of_nonneg_right (scalar hb hu k s) hd).trans_eq (by unfold d; ring)

theorem compare (hb : 0 < β) (hu : β ≤ 1) (h0 : ∀ j, 0 ≤ b j)
    (hm : Antitone b) (ha : Summable (fun k => ‖a k‖^2))
    {J : ℕ} (s : Finset ℕ) (hJ : ∀ j ∈ s, 5*j ≤ J) :
    ∑ j ∈ s, U β (scale j) a / (scale j)^β * b (5*j) ≤
      sumFactor β * truncated β b J a +
      (∑ j ∈ s, 1 / (scale j)^β * b (5*j)) * mass a := by
  have hm' : HasSum (fun k => ‖a k‖^2) (mass a) := by simpa [mass,energy] using ha.hasSum
  have hs : HasSum (fun k => ∑ j ∈ s, scale j * (v β (scale j) k * ‖a k‖^2) /
      (scale j)^β * b (5*j)) (∑ j ∈ s, U β (scale j) a / (scale j)^β * b (5*j)) := by
    refine hasSum_sum (f := fun j k => scale j * (v β (scale j) k * ‖a k‖^2) /
      (scale j)^β * b (5*j)) ?_
    intro j _
    exact (((zSum hu (scale_ge j) ha).mul_left _).div_const _).mul_right _
  refine hasSum_le ?_ hs (((truncSeries hu h0 hm ha J).mul_left _).add (hm'.mul_left _))
  intro k
  calc
    _ = (∑ j ∈ s, scale j * v β (scale j) k / (scale j)^β * b (5*j)) * ‖a k‖^2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pointwise hb hu h0 hm s hJ k)
      (sq_nonneg _)).trans_eq (by ring)

theorem start (hb : 0 < β) (hA : 0 < A) (M : ℝ) :
    ∃ i : ℕ, ∀ j ≥ i, 1 / (scale j)^β * M ≤ A / 2 := by
  have hbase := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hb
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (M / (A/2)) hbase
  refine ⟨i,fun j hj => ?_⟩
  have hn := h.le.trans (pow_le_pow_right₀ hbase.le hj)
  rw [one_div, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (positive j) β)]
  rw [div_le_iff₀ (half_pos hA)] at hn
  simpa only [scale, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm (j:ℝ) β] using hn

end Sum

/-- The entry index depends only on the equation exponent, the threshold
and a mass bound. All the other quantities may be chosen afterwards. -/
theorem lower_truncated (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A) (M : ℝ) :
    ∃ i : ℕ, ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → Antitone b →
      ∀ {a : Field}, Summable (fun k => ‖a k‖^2) → mass a ≤ M →
      ∀ {J : ℕ} (s : Finset ℕ), (∀ j ∈ s, i ≤ j) → (∀ j ∈ s, 5*j ≤ J) →
      (∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) →
      A/2 * ∑ j ∈ s, b (5*j) ≤ sumFactor β * truncated β b J a := by
  obtain ⟨i,hi⟩ := Sum.start hb hA M
  refine ⟨i,?_⟩
  intro b h0 hm a ha hM J s hs hJ hf
  have hu' := Sum.compare hb hu h0 hm ha s hJ
  have hl : A * ∑ j ∈ s, b (5*j) ≤ ∑ j ∈ s, U β (scale j) a / (scale j)^β * b (5*j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (h0 _)
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (Sum.positive j) β)).mpr (hf j hj)
  have he : (∑ j ∈ s, 1 / (scale j)^β * b (5*j)) * mass a ≤
      A/2 * ∑ j ∈ s, b (5*j) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_right_comm]
    have hp := Real.rpow_pos_of_pos (Sum.positive j) β
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 1 / (scale j)^β)).trans
        (hi j (hs j hj))) (h0 _)
  linarith only [hu',hl,he]

/-- The observed critical energy below 2^J grows at least linearly
with the number of available scales between i and J/5. -/
theorem lower_linear (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A) (M : ℝ) :
    ∃ i : ℕ, ∀ {a : Field}, Summable (fun k => ‖a k‖^2) → mass a ≤ M →
      ∀ {J : ℕ} (s : Finset ℕ), (∀ j ∈ s, i ≤ j) → (∀ j ∈ s, 5*j ≤ J) →
      (∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) →
      A/2 * (s.card : ℝ) ≤ sumFactor β * truncated β (fun _ => 1) J a := by
  obtain ⟨i,hi⟩ := lower_truncated hb hu hA M
  refine ⟨i,?_⟩
  intro a ha hM J s hs hJ hf
  simpa using hi (b := fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl) ha hM s hs hJ hf

end DSQG.Power
