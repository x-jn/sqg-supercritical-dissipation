/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Contact

/-! # Thresholds for the critical moment argument -/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint
open Set Filter Topology

def factor (β : ℝ) : ℝ := 120 / ((2:ℝ)^β - 1)

/-- The input neighbourhood involves the critical moment envelope, the mass,
and the excess. The scales and amplitudes are real, with no hidden cutoff. -/
def Admissible (β ν B L : ℝ) (a : Field) : Prop :=
  0 < B ∧ 1 ≤ L ∧ 65536 * (factor β * B) ≤ ν ∧
    65536 * (10 * Real.sqrt (mass a)) ≤ ν * L^β ∧
    8 * L^4 * excess a ≤ (B * L^β)^2 ∧ StrictEnvelope β B a

variable {β A B C L M R ν : ℝ}

theorem level_pos (hB : 0 < B) (hR : 0 < R) : 0 < level β B R := by
  unfold level
  positivity

theorem level_grows (hb : 0 < β) (hB : 0 < B) (hR : 1 ≤ R) :
    4 * level β B R ≤ level β B (2*R) := by
  have hR' := zero_lt_one.trans_le hR
  have hrb := Real.rpow_nonneg hR'.le β
  have hr : R^β ≤ (2*R)^β := Real.rpow_le_rpow hR'.le (by linarith) hb.le
  unfold level
  rw [show (4 : ℝ) = 2^2 by norm_num, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc
    _ = (2 * B * R^3) * R^β := by ring
    _ ≤ (B * (2*R)^3) * ((2*R)^β) :=
      mul_le_mul (by nlinarith only [show 0 ≤ B * R^3 by positivity]) hr hrb (by positivity)

/-- A contact at the reference scale or below it is ruled out by the excess.
This comparison is uniform as the scale tends to zero relative to L. -/
theorem scale_cost (_hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) (hR : 1 ≤ R)
    (hr : R ≤ L) (he : 8 * L^4 * A ≤ (B * L^β)^2) :
    4 * R^10 * A < level β B R := by
  have hr0 := zero_lt_one.trans_le hR
  have hl0 := hr0.trans_le hr
  have hcomp : R * L^β ≤ L * R^β := by
    have hx := Real.rpow_le_rpow_of_exponent_le
      ((one_le_div hr0).mpr hr) hu
    rw [Real.div_rpow hl0.le hr0.le, Real.rpow_one] at hx
    have hy := (div_le_div_iff₀ (Real.rpow_pos_of_pos hr0 β) hr0).mp hx
    exact (mul_comm _ _).trans_le hy
  have hcomp' : (B * L^β) * R^2 ≤ (B * R^β) * L^2 := by
    calc
      _ = B * (R * L^β) * R := by ring
      _ ≤ B * (L * R^β) * L :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcomp hB.le) hr hr0.le (by positivity)
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (by positivity) hcomp' 2
  have h3 := mul_le_mul_of_nonneg_right he (pow_nonneg hr0.le 4)
  have h4 : 8 * R^4 * A ≤ (B * R^β)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < L^4 by positivity)
    linarith only [h2,h3]
  have hp := level_pos (β := β) hB hr0
  unfold level at hp ⊢
  linarith only [mul_le_mul_of_nonneg_left h4 (pow_nonneg hr0.le 6), hp]

end DSQG.Endpoint
