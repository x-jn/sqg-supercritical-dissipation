/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideScales

/-!
# Comparing the fifth-order moments on adjacent radii
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

variable {β M : ℝ} {a : Field}

theorem twice_ge (hM : 1 ≤ M) : 1 ≤ 2*M := by linarith only [hM]

private theorem cap_jump (hM : 1 ≤ M) (k : Mode) : w5 (2*M) k ≤ 32*w5 M k := by
  have hm : min (radius k) (2*M) ≤ 2 * min (radius k) M := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min (by linarith only [radius_nonneg k]) le_rfl
  refine (pow_le_pow_left₀ (le_min (radius_nonneg k) (zero_le_one.trans (twice_ge hM))) hm 5).trans_eq ?_
  rw [mul_pow,w5]
  norm_num

theorem Y5_jump (ha : Rapid a) (hM : 1 ≤ M) : Y5 (2*M) a ≤ 32 * Y5 M a := by
  refine hasSum_le ?_ (Y5_series ha (twice_ge hM)).hasSum ((Y5_series ha hM).hasSum.mul_left 32)
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap_jump hM k) (sq_nonneg _)

theorem U5_jump (ha : Rapid a) (hM : 1 ≤ M) : U5 (2*M) a ≤ 64 * U5 M a := by
  have hp := zero_lt_one.trans_le hM
  have h : Z5 (2*M) a ≤ 32 * Z5 M a := by
    refine hasSum_le ?_ (Z5_series ha (twice_ge hM)).hasSum ((Z5_series ha hM).hasSum.mul_left 32)
    intro k
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [v5,v5,← mul_div_assoc]
    exact div_le_div₀ (by have := w5_nonneg hp.le k; positivity) (cap_jump hM k)
      (hp.trans_le (le_max_right _ _)) (max_le_max_left _ (by linarith only [hp]))
  unfold U5
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

/-- The derivative of the larger moment sees the difference of the two
moments because their weights agree below M. -/
theorem G5_lower (ha : Rapid a) (hM : 1 ≤ M) (hb : 0 < β) (hu : β ≤ 1) :
    M^β * (U5 (2*M) a - U5 M a) ≤ 2*M * G5 β (2*M) a := by
  have hp := zero_lt_one.trans_le hM
  have hm := twice_ge hM
  refine hasSum_le ?_ ((((Z5_series ha hm).hasSum.mul_left (2*M)).sub
    ((Z5_series ha hM).hasSum.mul_left M)).mul_left (M^β))
    ((G5_series ha hm hb hu).hasSum.mul_left (2*M))
  intro k
  have h2 := v5_nonneg (zero_le_one.trans hm) k
  have hr := radius_nonneg k
  have hrb := Real.rpow_nonneg hr β
  rcases le_total (radius k) M with h | h
  · have he : 2*M * v5 (2*M) k = M * v5 M k := by
      rw [v5,v5,max_eq_right h,max_eq_right (by linarith only [h,hp] : radius k ≤ 2*M),
        mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ (by positivity : 2*M ≠ 0),w5,w5,
        min_eq_left h,min_eq_left (by linarith only [h,hp] : radius k ≤ 2*M)]
    rw [← mul_assoc (2*M),← mul_assoc M,he,sub_self,mul_zero]
    positivity
  have h' := Real.rpow_le_rpow hp.le h hb.le
  have hh := v5_nonneg hp.le k
  linarith only [mul_le_mul_of_nonneg_right h'
    (show 0 ≤ 2*M * v5 (2*M) k * ‖a k‖^2 by positivity),
    show 0 ≤ M^β * (M * (v5 M k * ‖a k‖^2)) by positivity]

private theorem split_weight (hM : 1 ≤ M) (k : Mode) :
    w5 M k ≤ 2 * (M * v5 M k) + w5 (2*M) k / 32 := by
  have hp := zero_lt_one.trans_le hM
  have hw := w5_nonneg hp.le k
  have hv := v5_nonneg hp.le k
  have hh := w5_nonneg (zero_le_one.trans (twice_ge hM)) k
  rcases le_total (radius k) (2*M) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_assoc,v5,← mul_div_assoc,le_div_iff₀ (hp.trans_le (le_max_right _ _))]
    rw [mul_comm (2*M)]
    exact mul_le_mul_of_nonneg_left (max_le h (by linarith only [hp])) hw
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [w5,w5,min_eq_right h,min_eq_right (by linarith only [h,hp] : M ≤ radius k)]
    exact le_of_eq (by ring)

theorem Y5_split (ha : Rapid a) (hM : 1 ≤ M) :
    Y5 M a ≤ 2 * U5 M a + (1/32) * Y5 (2*M) a := by
  refine hasSum_le ?_ (Y5_series ha hM).hasSum
    ((((Z5_series ha hM).hasSum.mul_left M).mul_left 2).add
      ((Y5_series ha (twice_ge hM)).hasSum.mul_left (1/32)))
  intro k
  exact (mul_le_mul_of_nonneg_right (split_weight hM k) (sq_nonneg ‖a k‖)).trans_eq (by ring)

theorem endpoint_compare (ha : Rapid a) (hM : 1 ≤ M) :
    Endpoint.Y M a ≤ M^5 * Y5 M a := by
  refine hasSum_le ?_ (Endpoint.Y_series ha M).hasSum ((Y5_series ha hM).hasSum.mul_left (M^5))
  intro k
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let r := min (radius k) M
  have hr : 0 ≤ r := le_min (radius_nonneg k) (zero_le_one.trans hM)
  have hm := zero_le_one.trans hM
  change (max 1 r ^ 5 - 1)^2 ≤ M^5 * r^5
  rcases le_total r 1 with h | h
  · rw [max_eq_left h]
    norm_num
    positivity
  rw [max_eq_right h]
  have h' : r ≤ M := min_le_right _ _
  calc
    _ ≤ (r^5)^2 := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ h)) (by linarith) _
    _ = r^5 * r^5 := by ring
    _ ≤ _ := by gcongr

theorem Y5_cap (ha : Rapid a) (hM : 1 ≤ M) : Y5 M a ≤ sob 5 a := by
  refine hasSum_le ?_ (Y5_series ha hM).hasSum (ha.energy_series (w:=fun k => weight 5 k ^ 2) (weight_square 5)).hasSum
  intro k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact ((le_abs_self _).trans (w5_bound hM k)).trans
    (le_self_pow₀ (show 1 ≤ weight 5 k from one_le_pow₀ (le_add_of_nonneg_right
      (radius_nonneg _))) (by norm_num))

end DSQG.Cascade.Wide
