/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Defs
public import Sqg.Endpoint.Threshold
import Mathlib.Tactic.FieldSimp

/-! # Dependence of the waiting times and threshold on the power -/
@[expose] public section
noncomputable section
namespace DSQG.Power
variable {β ν N : ℝ}

theorem gap_pos (hb : 0 < β) : 0 < gap β :=
  half_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb))

theorem two_pow (β : ℝ) : (2:ℝ)^β = 1 + 2 * gap β := by unfold gap; ring

theorem two_bound (hu : β ≤ 1) : (2:ℝ)^β ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu).trans_eq (Real.rpow_one _)

theorem gap_le (hu : β ≤ 1) : gap β ≤ 1 := by
  linarith only [two_bound hu, two_pow β]

theorem width_pos (hb : 0 < β) : 0 < width β := by
  have := gap_pos hb
  unfold width
  positivity

theorem width_ge (hb : 0 < β) (hu : β ≤ 1) : 256 ≤ width β := by
  have h := gap_pos hb
  rw [width, le_div_iff₀ (by positivity)]
  nlinarith only [show gap β ^ 2 ≤ 1 from pow_le_one₀ h.le (gap_le hu)]

theorem size_pos (hb : 0 < β) (hn : 0 < ν) : 0 < size β ν := by
  have := gap_pos hb
  unfold size
  positivity

theorem level_pos (hb : 0 < β) (hn : 0 < ν) (hN : 0 < N) : 0 < level β ν N :=
  mul_pos (sq_pos_of_pos (size_pos hb hn)) (Real.rpow_pos_of_pos hN β)

theorem level_double (β ν : ℝ) (hN : 0 < N) :
    level β ν (2*N) = (1 + 2 * gap β) * level β ν N := by
  unfold level
  rw [Real.mul_rpow (by norm_num) hN.le, two_pow]
  ring

theorem eps_bound (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    65536 * (Endpoint.factor β * size β ν) ≤ ν := by
  have hg := gap_pos hb
  rw [Endpoint.factor, two_pow, add_sub_cancel_left, size]
  field_simp
  nlinarith only [show gap β ^ 3 ≤ 1 from pow_le_one₀ hg.le (gap_le hu)]

/-- Time left in a summable ascending sequence of waits. -/
def remaining (β ν N : ℝ) := width β / 2 / (ν*N^β)

theorem remaining_pos (hb : 0 < β) (hn : 0 < ν) (hN : 0 < N) :
    0 < remaining β ν N :=
  div_pos (half_pos (width_pos hb)) (mul_pos hn (Real.rpow_pos_of_pos hN β))

theorem split_wait (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hN : 0 < N) :
    32 / (gap β * (ν * N^β)) ≤ remaining β ν N - remaining β ν (2*N) := by
  have hg := gap_pos hb
  have hn' := Real.rpow_pos_of_pos hN β
  rw [remaining, remaining, Real.mul_rpow (by norm_num) hN.le, two_pow, width]
  field_simp
  nlinarith only [hg, gap_le hu]

theorem growth_cost (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    1024 * (64 / gap β) * (8 * size β ν) ≤ ν / (16 * width β) := by
  have hg := gap_pos hb
  rw [width, size]
  field_simp
  linarith only [gap_le hu]

theorem cost_step (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ν / (16 * width β) ≤ gap β * ν / 32 := by
  have hg := gap_pos hb
  rw [width]
  field_simp
  linarith only [gap_le hu]

end DSQG.Power
