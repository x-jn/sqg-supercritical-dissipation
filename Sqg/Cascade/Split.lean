/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Basic
public import Sqg.Cascade.Scale
public import Sqg.Cascade.Summation
public import Sqg.Endpoint.Geometry

/-! # A starting ratio bound from two truncated moments -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade

open Endpoint (scale scale_ge)

def Good (β M : ℝ) (a : Field) : Prop :=
  ∀ j : ℕ, Y (scale j) a ≤ M * normScale β (scale j)

variable {R L β M c : ℝ} {a : Field}

theorem good_of_critical (hb : 3/4 ≤ β) (hu : β ≤ 1) (ha : Rapid a)
    (h : 32 * critical β a ≤ M) : Good β M a := by
  intro j
  have hi := (critical_sum hb hu ha {j}).trans h
  rw [Finset.sum_singleton] at hi
  exact (div_le_iff₀ (norm_pos β (zero_lt_one.trans_le (scale_ge j)))).mp hi

theorem scale_add (j k : ℕ) : scale (j+k) = scale j * scale k := pow_add _ _ _

theorem upscale (ha : Rapid a) (hR : 1 ≤ R) (hL : 1 ≤ L) :
    Y (L*R) a ≤ L^3 * Y R a := by
  refine hasSum_le (fun k => ?_) (Y_series ha (one_le_mul_of_one_le_of_one_le hL hR)).hasSum
    ((Y_series ha hR).hasSum.mul_left (L^3))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [w,w,← mul_pow]
  refine pow_le_pow_left₀ (le_min (radius_nonneg _) (by positivity)) ?_ _
  rcases le_total (radius k) R with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left (radius_nonneg _) hL)
  · rw [min_eq_right h]
    exact min_le_right _ _

private theorem split_weight (hR : 1 ≤ R) (hL : 1 ≤ L) (k : Mode) :
    L^3 * w R k ≤ L^3 * (L*R) * v R k + w (L*R) k := by
  have hp := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hL
  rcases le_total (radius k) (L*R) with h | h
  · have hw := w_nonneg hp.le k
    have hm : 0 < max (radius k) R := hp.trans_le (le_max_right _ _)
    refine le_add_of_le_of_nonneg ?_ (w_nonneg (by positivity) k)
    rw [mul_assoc, v]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hm, mul_comm (w R k)]
    exact mul_le_mul_of_nonneg_right (max_le h (le_mul_of_one_le_left hp.le hL)) hw
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (v_nonneg hp.le k)) ?_
    rw [w,w,min_eq_right ((le_mul_of_one_le_left hp.le hL).trans h),min_eq_right h,mul_pow]

theorem moment_split (ha : Rapid a) (hR : 1 ≤ R) (hL : 1 ≤ L) :
    L^3 * Y R a ≤ L^3 * (L*R) * Z R a + Y (L*R) a := by
  refine hasSum_le (fun k => ?_) ((Y_series ha hR).hasSum.mul_left (L^3))
    (((Z_series ha hR).hasSum.mul_left (L^3 * (L*R))).add
      (Y_series ha (one_le_mul_of_one_le_of_one_le hL hR)).hasSum)
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (split_weight hR hL k) (sq_nonneg _)

theorem ratio_bound (ha : Rapid a) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hu : β ≤ 1) (hm : 0 < M) (hM : 2*M ≤ L^2*c)
    (hy : c * normScale β R ≤ Y R a)
    (hy' : Y (L*R) a ≤ M * normScale β (L*R)) :
    Y R a ≤ 2*L*R * Z R a := by
  have hp := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hL
  have he : normScale β L ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hu] : 2*β-1 ≤ 1)).trans_eq
      (Real.rpow_one _)
  rw [norm_mul _ hl hp] at hy'
  have hv : 2 * Y (L*R) a ≤ L^3 * Y R a := by
    calc
      _ ≤ 2 * (M * (L * normScale β R)) := by
        have hr := norm_pos β hp
        exact mul_le_mul_of_nonneg_left (hy'.trans (by gcongr)) (by norm_num)
      _ = (2*M) * (L * normScale β R) := by ring
      _ ≤ (L^2*c) * (L * normScale β R) :=
        mul_le_mul_of_nonneg_right hM (mul_pos hl (norm_pos β hp)).le
      _ = L^3 * (c * normScale β R) := by ring
      _ ≤ L^3 * Y R a := mul_le_mul_of_nonneg_left hy (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hl 3)
  linarith only [hv,moment_split ha hR hL]

end DSQG.Cascade
