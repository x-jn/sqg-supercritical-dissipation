/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Defs
public import Sqg.Floor.WeightedTails

/-!
# Summing the dyadic moments for every fixed positive dissipation exponent

The cubic summation inequality at exponent (1+β)/2 controls the new
weight after multiplication by the fixed radius factor r^(1-β).
The estimate of the discarded part only uses the total mass.
-/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Endpoint (scale scale_ge)

def sumFactor (β : ℝ) := 6 / ((2:ℝ)^β - 1)

theorem sumFactor_pos {β : ℝ} (hb : 0 < β) : 0 < sumFactor β :=
  div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb))

namespace Sum

variable {β M : ℝ} {a : Field}

theorem positive (j : ℕ) : 0 < scale j := zero_lt_one.trans_le (scale_ge j)

theorem wpos (β : ℝ) (hM : 0 < M) (k : Mode) : 0 ≤ w β M k :=
  Real.rpow_nonneg (le_min (radius_nonneg _) hM.le) _

theorem vpos (β : ℝ) (hM : 0 < M) (k : Mode) : 0 ≤ v β M k :=
  div_nonneg (wpos β hM k) (hM.le.trans (le_max_right _ _))

theorem wcap (hu : β ≤ 1) (hM : 0 < M) (k : Mode) : w β M k ≤ M^(4-β) :=
  Real.rpow_le_rpow (le_min (radius_nonneg _) hM.le) (min_le_right _ _) (by linarith)

theorem zSum (hu : β ≤ 1) (hM : 1 ≤ M) (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => v β M k * ‖a k‖^2) (Z β M a) := by
  have hp := zero_lt_one.trans_le hM
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (vpos β hp k) (sq_nonneg _)) ?_ (ha.mul_left (M^(4-β))))
  intro k
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (wpos β hp k) (hM.trans (le_max_right _ _))).trans
      (wcap hu hp k)) (sq_nonneg _)

theorem scalar (hb : 0 < β) (hu : β ≤ 1) (k : Mode) (s : Finset ℕ) :
    ∑ j ∈ s, w β (scale j) k / (scale j)^β ≤ sumFactor β * radius k ^ (4-2*β) := by
  by_cases hk : k = 0
  · subst k
    have hz (j : ℕ) : w β (scale j) 0 = 0 := by
      rw [w,radius_zero,min_eq_left (positive j).le, Real.zero_rpow (by linarith : 4-β ≠ 0)]
    simp only [hz, zero_div, Finset.sum_const_zero, radius_zero,
      Real.zero_rpow (by linarith : 4-2*β ≠ 0), mul_zero]
    exact le_rfl
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hs := Floor.Weighted.scalar (β := (1+β)/2) (by linarith) (by linarith) k s
  unfold Cascade.normScale at hs
  rw [show 2*((1+β)/2)-1 = β by ring, show 4-2*((1+β)/2) = 3-β by ring] at hs
  calc
    _ ≤ ∑ j ∈ s, Cascade.w (scale j) k / (scale j)^β * radius k ^ (1-β) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hmin := lt_min hr (positive j)
      rw [w, show 4-β = 3 + (1-β) by ring, Real.rpow_add hmin, Real.rpow_ofNat,
        Cascade.w, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hmin.le _)) (Real.rpow_nonneg (positive j).le _)
      exact Real.rpow_le_rpow hmin.le (min_le_left _ _) (by linarith)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hr.le (1-β))).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hr, show 3-β+(1-β)=4-2*β by ring]
      rfl

theorem near (β : ℝ) (j : ℕ) (k : Mode) :
    scale j * v β (scale j) k / (scale j)^β ≤ w β (scale j) k / (scale j)^β := by
  have hp := positive j
  have hm := hp.trans_le (le_max_right (radius k) _)
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
  rw [v, ← mul_div_assoc, div_le_iff₀ hm, mul_comm (w _ _ _)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (wpos β hp _)

theorem far (hb : 0 < β) (hu : β ≤ 1) (j : ℕ) {k : Mode}
    (hr : scale (5*j) ≤ radius k) :
    scale j * v β (scale j) k / (scale j)^β ≤ 1 / (scale j)^β := by
  have hp := positive j
  have hm := hp.trans_le (le_max_right (radius k) _)
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
  rw [v, ← mul_div_assoc, div_le_iff₀ hm, one_mul]
  have h₁ : w β (scale j) k ≤ scale j ^ 4 := by
    refine (wcap hu hp k).trans ?_
    rw [← Real.rpow_ofNat (scale j) 4]
    exact Real.rpow_le_rpow_of_exponent_le (scale_ge j) (by norm_num; linarith)
  calc
    _ ≤ scale j * scale j ^ 4 := mul_le_mul_of_nonneg_left h₁ hp.le
    _ = scale (5*j) := by rw [scale, scale, Nat.mul_comm 5 j, pow_mul]; ring
    _ ≤ _ := hr.trans (le_max_left _ _)

end Sum
end DSQG.Power
