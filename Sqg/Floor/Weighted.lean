/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Defs

/-!
# Logarithmically weakened critical energy

The multiplier of U at radius r has the extra factor M / max(r,M) relative
to the multiplier of Y. At M = 2^j this factor absorbs the entire difference
between the weights 1 / (1+j) and 1 / (1+log(1+r)). The remaining dyadic
sum can be tested on a single mode in the unweighted estimate.
-/

@[expose] public section
noncomputable section
namespace DSQG.Floor
open Cascade

/-- The squared critical Sobolev seminorm with one logarithm removed.
Use the series only after verifying summability. -/
def weightedCritical (β : ℝ) (a : Field) : ℝ :=
  energy (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k))) a

namespace Weighted

private lemma log_one {r : ℝ} (hr : 0 ≤ r) : 1 ≤ 1 + Real.log (1+r) :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right hr))

private lemma log_pos {r : ℝ} (hr : 0 ≤ r) : 0 < 1 + Real.log (1+r) :=
  zero_lt_one.trans_le (log_one hr)

theorem nonneg (β : ℝ) (a : Field) : 0 ≤ weightedCritical β a :=
  tsum_nonneg (fun k => mul_nonneg (div_nonneg (Real.rpow_nonneg (radius_nonneg k) _)
    (log_pos (radius_nonneg k)).le) (sq_nonneg _))

theorem series {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1) {a : Field} (ha : Rapid a) :
    Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (Summation.critical_series_gt_half hb hu ha)
  · exact fun k => mul_nonneg (div_nonneg (Real.rpow_nonneg (radius_nonneg k) _)
      (log_pos (radius_nonneg k)).le) (sq_nonneg _)
  · exact fun k => mul_le_mul_of_nonneg_right
      (div_le_self (Real.rpow_nonneg (radius_nonneg k) _) (log_one (radius_nonneg k)))
      (sq_nonneg _)

/-- Above the cutoff, use log(x) ≤ x−1 at x = (1+r)/M.
This argument also covers the low frequencies, including r = 0. -/
theorem scale_log (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Endpoint.scale j / max r (Endpoint.scale j) / ((j:ℝ)+1) ≤
      2 / (1 + Real.log (1+r)) := by
  let M := Endpoint.scale j
  have hM : 1 ≤ M := Endpoint.scale_ge j
  have hp := zero_lt_one.trans_le hM
  have hm : 0 < max r M := hp.trans_le (le_max_right _ _)
  have h₂ : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  have hlog : Real.log M ≤ (j:ℝ) := by
    unfold M Endpoint.scale
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) h₂
  have hx := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1+r) hp)
  rw [Real.log_div (by positivity) hp.ne'] at hx
  have h : 1 + Real.log (1+r) ≤ (j:ℝ) + (1+r) / M := by linarith
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_add M (j:ℝ), mul_div_cancel₀ _ hp.ne'] at h'
  change M / max r M / ((j:ℝ)+1) ≤ _
  rw [div_div, div_le_div_iff₀ (by positivity) (log_pos hr)]
  have hj := mul_le_mul_of_nonneg_left (le_max_right r M) (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [h', hj, hM, le_max_left r M, le_max_right r M,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hm.le]

/-- Recover the scalar kernel bound from the dyadic estimate for rapid fields. -/
theorem scalar {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1) (k : Mode) (s : Finset ℕ) :
    ∑ j ∈ s, w (Endpoint.scale j) k / normScale β (Endpoint.scale j) ≤
      6 / ((2:ℝ)^(2*β-1) - 1) * radius k ^ (4-2*β) := by
  let b : Field := fun p => if p = k then 1 else 0
  have hb' : Rapid b := fun _ =>
    summable_of_ne_finset_zero (s := {k}) (fun p hp => by
      simp only [Finset.mem_singleton] at hp
      simp [b, hp])
  have he (W : Mode → ℝ) : energy W b = W k := by
    unfold energy
    rw [tsum_eq_single k (fun p hp => by simp [b, hp])]
    simp [b]
  simpa only [Y, critical, he, Endpoint.scale] using
    Summation.critical_sum_gt_half hb hu hb' s

theorem partial_series (β : ℝ) {a : Field} (ha : Summable (fun k => ‖a k‖^2))
    (s : Finset ℕ) :
    HasSum (fun k => ∑ j ∈ s, Endpoint.scale j * (v (Endpoint.scale j) k * ‖a k‖^2) /
      normScale β (Endpoint.scale j) / ((j:ℝ)+1))
      (∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) / ((j:ℝ)+1)) := by
  refine hasSum_sum (f := fun j k => Endpoint.scale j * (v (Endpoint.scale j) k * ‖a k‖^2) /
    normScale β (Endpoint.scale j) / ((j:ℝ)+1)) ?_
  intro j _
  exact (((Cascade.Quotient.Z_sum_l2 (Endpoint.scale_ge j) ha).mul_left _).div_const _).div_const _

/-- Explicit bound at every finite set of scales, also for weak terminal traces. -/
theorem upper_gt_half {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1)
    {a : Field} (ha : Summable (fun k => ‖a k‖^2))
    (hw : Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2))
    (s : Finset ℕ) :
    ∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) / ((j:ℝ)+1) ≤
      12 / ((2:ℝ)^(2*β-1) - 1) * weightedCritical β a := by
  refine hasSum_le ?_ (partial_series β ha s) (hw.hasSum.mul_left _)
  intro k
  have hL := log_pos (radius_nonneg k)
  calc
    _ ≤ ∑ j ∈ s, 2 / (1 + Real.log (1 + radius k)) *
        (w (Endpoint.scale j) k / normScale β (Endpoint.scale j) * ‖a k‖^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hM := zero_le_one.trans (Endpoint.scale_ge j)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (scale_log j (radius_nonneg k))
        (mul_nonneg (div_nonneg (w_nonneg hM k) (Real.rpow_nonneg hM (2*β-1))) (sq_nonneg ‖a k‖)))
      exact le_of_eq (by unfold v normScale; ring)
    _ ≤ 2 / (1 + Real.log (1 + radius k)) *
        (6 / ((2:ℝ)^(2*β-1) - 1) * radius k ^ (4-2*β) * ‖a k‖^2) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (scalar hb hu k s) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

theorem upper {β : ℝ} (hb : 3/4 ≤ β) (hu : β ≤ 1)
    {a : Field} (ha : Summable (fun k => ‖a k‖^2))
    (hw : Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2))
    (s : Finset ℕ) :
    ∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) / ((j:ℝ)+1) ≤
      36 * weightedCritical β a := by
  refine (upper_gt_half (by linarith) hu ha hw s).trans ?_
  apply mul_le_mul_of_nonneg_right _ (nonneg β a)
  have ht := Cascade.four_thirds (by linarith : 1/2 ≤ 2*β-1)
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem entry_nonneg (β : ℝ) (a : Field) (j : ℕ) :
    0 ≤ U (Endpoint.scale j) a / normScale β (Endpoint.scale j) / ((j:ℝ)+1) := by
  have hM := Endpoint.scale_ge j
  have hp := zero_lt_one.trans_le hM
  exact div_nonneg (div_nonneg (mul_nonneg hp.le (Z_nonneg hM a))
    (norm_pos β hp).le) (by positivity)

theorem dyadic_series {β : ℝ} (hb : 1/2 < β) (hu : β ≤ 1)
    {a : Field} (ha : Summable (fun k => ‖a k‖^2))
    (hw : Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2)) :
    Summable (fun j : ℕ => U (Endpoint.scale j) a / normScale β (Endpoint.scale j) /
      ((j:ℝ)+1)) :=
  summable_of_sum_le (entry_nonneg β a) (upper_gt_half hb hu ha hw)

/-- A positive lower bound for every sufficiently large normalized cutoff
excludes a finite logarithmically weakened critical energy. -/
theorem obstruction {β A : ℝ} (hb : 1/2 < β) (hu : β ≤ 1) (hA : 0 < A)
    {a : Field} (ha : Summable (fun k => ‖a k‖^2)) (i : ℕ)
    (h : ∀ j, i ≤ j → A * normScale β (Endpoint.scale j) ≤ U (Endpoint.scale j) a) :
    ¬ Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2) := by
  intro hw
  have hs := (dyadic_series hb hu ha hw).div_const A
  have hh : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)) := by
    apply (summable_nat_add_iff i).mp
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((summable_nat_add_iff i).mpr hs)
    intro j
    rw [le_div_iff₀ hA, div_mul_eq_mul_div, one_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_div_iff₀ (norm_pos β (zero_lt_one.trans_le (Endpoint.scale_ge _)))).mpr
      (h (j+i) (by omega))
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hh))

end Weighted

theorem weighted_upper_general {β : ℝ} (hb : 3/4 ≤ β) (hu : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Field, Summable (fun k => ‖a k‖^2) →
      Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2) →
      ∀ s : Finset ℕ,
        ∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) / ((j:ℝ)+1) ≤
          C * weightedCritical β a :=
  ⟨36, by norm_num, fun _ ha hw => Weighted.upper hb hu ha hw⟩

theorem weighted_upper {β : ℝ} (hb : 3/4 ≤ β) (hu : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Field, Rapid a → ∀ s : Finset ℕ,
      ∑ j ∈ s, U (Endpoint.scale j) a / normScale β (Endpoint.scale j) / ((j:ℝ)+1) ≤
        C * weightedCritical β a := by
  obtain ⟨C, hC, h⟩ := weighted_upper_general hb hu
  refine ⟨C, hC, fun a ha => h a ?_ (Weighted.series (by linarith) hu ha)⟩
  simpa only [one_mul] using
    ha.energy_series (m := 0) (w := fun _ => 1) (fun _ => by simp [weight])

end DSQG.Floor
