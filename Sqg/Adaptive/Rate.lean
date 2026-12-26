/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Basic
public import Sqg.Adaptive.Grad
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the rate by the barriers and the adjacent differences

Young's inequality allocates each square root of a difference between
the fixed cost and a term with weight 1/(i+1). The latter is precisely
the weight deducted on advancing to the next stage.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span)

variable (p : Frame) {B : Barrier} {m i : ℕ} {z : ℝ}

private theorem rate_term (hr : regular p B) (hi : i < p.J) (hz : z ∈ Icc 0 p.top)
    (ht : z ≤ span p.β + i) :
    ampl * Real.sqrt (p.diff i z) ≤
      toll p.β * (((i:ℝ)+1) * B i) + rho p.β * (part p B i z / ((i:ℝ)+1)) := by
  let X := toll p.β * (((i:ℝ)+1) * B i)
  let Y := rho p.β * (part p B i z / ((i:ℝ)+1))
  have hρ := rho_pos p.hb
  have hX : 0 < X := mul_pos (toll_pos p.hb) (mul_pos (by positivity) (hr.1 i hi.le))
  have hY : 0 ≤ Y := mul_nonneg hρ.le (div_nonneg (part_nn p hr hi hz) (by positivity))
  have hprod : X * Y = ampl^2 * (factor p.β * part p B i z * B i) := by
    unfold X Y toll
    field_simp
  apply (le_div_iff₀' ampl_pos).mp
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg (add_nonneg hX.le hY) ampl_pos.le,?_⟩
  refine (diff_le p hr hi hz ht).trans ?_
  rw [div_pow,le_div_iff₀' (pow_pos ampl_pos _),← hprod]
  change X * Y ≤ (X+Y)^2
  linarith only [sq_nonneg X,sq_nonneg Y,mul_nonneg hX.le hY]

theorem rate_le (hr : regular p B) (hm : m ≤ p.J) (hz : z ∈ Icc 0 p.top)
    (ht : z ≤ span p.β + m) (hh : held p B m z) :
    p.rate m z ≤ cost p B m + rho p.β * feePart p B m z := by
  have hsum : ampl * (∑ i ∈ Finset.Ico m p.J, Real.sqrt (p.diff i z)) ≤
      toll p.β * (∑ i ∈ Finset.Ico m p.J, ((i:ℝ)+1) * B i) + rho p.β * feePart p B m z := by
    unfold feePart
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    obtain ⟨hmi,hij⟩ := Finset.mem_Ico.mp hi
    exact rate_term p hr hij hz (ht.trans (add_le_add le_rfl (Nat.cast_le.mpr hmi)))
  refine (rate_diff p hm hz).trans ?_
  rw [mul_add,cost,add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hh m ⟨le_rfl,hm⟩)) ampl_pos.le) hsum

end DSQG.Adaptive
