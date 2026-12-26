/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
public import Sqg.Endpoint.Threshold
import Mathlib.Tactic.FieldSimp

/-! # The similarity interval and its dyadic subdivision -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade

def capLevel (β ν N : ℝ) := small ν * normScale β N

def remaining (β ν N : ℝ) := 128 / (ν * N^β)

variable {N ν β : ℝ}

theorem four_thirds {a : ℝ} (hb : 1/2 ≤ a) : 4/3 ≤ (2:ℝ)^a := by
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb)
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt_of_sq_le (by norm_num : ((4:ℝ)/3)^2 ≤ 2))

theorem norm_pos (β : ℝ) (hN : 0 < N) : 0 < normScale β N :=
  Real.rpow_pos_of_pos hN _

theorem norm_mul (β : ℝ) {R : ℝ} (hR : 0 < R) (hN : 0 < N) :
    normScale β (R*N) = normScale β R * normScale β N :=
  Real.mul_rpow hR.le hN.le

theorem norm_identity (β : ℝ) (hN : 0 < N) :
    N * normScale β N = (N^β)^2 := by
  rw [normScale,Real.rpow_sub hN, Real.rpow_one, mul_div_cancel₀ _ hN.ne',
    two_mul,Real.rpow_add hN,pow_two]

theorem norm_grows (hb : 3/4 ≤ β) (hN : 0 < N) :
    4/3 * normScale β N ≤ normScale β (2*N) := by
  rw [norm_mul _ (by norm_num) hN]
  exact mul_le_mul_of_nonneg_right (four_thirds (by linarith only [hb])) (norm_pos β hN).le

theorem small_pos (hn : 0 < ν) : 0 < small ν := by unfold small; positivity

theorem level_pos (β : ℝ) (hn : 0 < ν) (hN : 0 < N) :
    0 < capLevel β ν N := mul_pos (small_pos hn) (norm_pos β hN)

theorem level_grows (hb : 3/4 ≤ β) (hn : 0 < ν) (hN : 0 < N) :
    4/3 * capLevel β ν N ≤ capLevel β ν (2*N) := by
  unfold capLevel
  linarith only [mul_le_mul_of_nonneg_left (norm_grows hb hN) (small_pos hn).le]

theorem eps_bound (hb : 3/4 ≤ β) (hn : 0 < ν) :
    65536 * (Endpoint.factor β * (ν / 2^32)) ≤ ν := by
  have hp := four_thirds (show 1/2 ≤ β by linarith only [hb])
  have hf : Endpoint.factor β ≤ 360 := by
    unfold Endpoint.factor
    rw [div_le_iff₀ (by linarith only [hp])]
    linarith only [hp]
  linarith only [mul_le_mul_of_nonneg_right hf hn.le,hn]

theorem remaining_pos (β : ℝ) (hn : 0 < ν) (hN : 0 < N) :
    0 < remaining β ν N := by unfold remaining; positivity

theorem split_wait (hb : 3/4 ≤ β) (hn : 0 < ν) (hN : 0 < N) :
    32 / (ν * N^β) ≤ remaining β ν N - remaining β ν (2*N) := by
  have hr := four_thirds (show 1/2 ≤ β by linarith only [hb])
  unfold remaining
  rw [Real.mul_rpow (by norm_num) hN.le]
  have h1 := Real.rpow_pos_of_pos hN β
  have h2 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) β
  field_simp
  linarith only [hr]

theorem drift_small (β : ℝ) (hn : 0 < ν) (hN : 0 < N) {y : ℝ}
    (hy : y ≤ 8 * capLevel β ν N) :
    65536 * Real.sqrt ((2*N) * y) ≤ (ν * N^β)/4096 := by
  have hp := Real.rpow_pos_of_pos hN β
  have hroot : Real.sqrt ((2*N) * y) ≤ 4 * ν / 2^32 * N^β := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*N)).trans_eq ?_
    unfold capLevel small
    rw [mul_pow,← norm_identity β hN]
    ring
  linarith only [hroot, mul_pos hn hp]

end DSQG.Cascade
