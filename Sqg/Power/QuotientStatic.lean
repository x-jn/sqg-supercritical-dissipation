/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Defs
public import Sqg.Cascade.Basic
public import Sqg.Cascade.QuotientStatic

/-!
# Reduction to the cubic pair at a single time

A common bounded multiplier transfers all four moments of the order
4−β pair to the cubic pair. Only the algebraic estimates are transferred.
The time derivatives have to be computed on the original solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.Power.Quotient

variable {β N C : ℝ} {a : Field}

/-- A truncated derivative of order (1−β)/2. -/
def lift (β N : ℝ) (a : Field) : Field :=
  fun k => Real.sqrt ((min (radius k) N) ^ (1-β)) • a k

theorem norm_lift (hN : 1 ≤ N) (β : ℝ) (a : Field) (k : Mode) :
    ‖lift β N a k‖^2 = (min (radius k) N)^(1-β) * ‖a k‖^2 := by
  rw [lift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Real.rpow_nonneg (le_min (radius_nonneg k) (zero_le_one.trans hN)) _)]

theorem rapid_lift (ha : Rapid a) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Rapid (lift β N a) := by
  intro n
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    ?_ ((ha n).mul_left (Real.sqrt (N^(1-β))))
  intro k
  rw [lift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Real.rpow_le_rpow
    (le_min (radius_nonneg k) (zero_le_one.trans hN)) (min_le_right _ _) (sub_nonneg.mpr hu)))
    (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))

private theorem factorization (hu : β ≤ 1) (hN : 1 ≤ N) (k : Mode) :
    w β N k = Cascade.w N k * (min (radius k) N)^(1-β) := by
  have hn := le_min (radius_nonneg k) (zero_le_one.trans hN)
  rw [w, Cascade.w, show 4-β = (3:ℕ) + (1-β) by push_cast; ring,
    Real.rpow_add_of_nonneg hn (by positivity) (sub_nonneg.mpr hu), Real.rpow_natCast]

theorem Y_lift (hu : β ≤ 1) (hN : 1 ≤ N) (a : Field) :
    Cascade.Y N (lift β N a) = Y β N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN, factorization hu hN, mul_assoc]

theorem Z_lift (hu : β ≤ 1) (hN : 1 ≤ N) (a : Field) :
    Cascade.Z N (lift β N a) = Z β N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN, v, Cascade.v, factorization hu hN]
  ring

theorem D_lift (hu : β ≤ 1) (hN : 1 ≤ N) (a : Field) :
    Cascade.D β N (lift β N a) = D β N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN, factorization hu hN]
  ring

theorem G_lift (hu : β ≤ 1) (hN : 1 ≤ N) (a : Field) :
    Cascade.G β N (lift β N a) = G β N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN, v, Cascade.v, factorization hu hN]
  ring

/-- A one-sided comparison valid at each radius above the cutoff. -/
theorem dispersion (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) (hcN : N ≤ C) :
    C ^ β * (Y β N a - C * Z β N a) ≤ D β N a - C * G β N a := by
  have h := rapid_lift ha hu hN
  rw [← Y_lift hu hN, ← Z_lift hu hN, ← D_lift hu hN, ← G_lift hu hN]
  exact Cascade.Quotient.dispersion hb (zero_lt_one.trans_le hN) hcN
    (Cascade.Y_series h hN) (Cascade.Z_series h hN)
    (Cascade.D_series h hN hb hu) (Cascade.G_series h hN hb hu)

/-- Concavity bounds the relative loss by a power of the comparison radius. -/
theorem tangent (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) (hC : 0 < C)
    (hy : Y β N a ≤ C * Z β N a) :
    G β N a ≤ C ^ β * Z β N a := by
  have h := rapid_lift ha hu hN
  rw [← Y_lift hu hN, ← Z_lift hu hN] at hy
  rw [← G_lift hu hN, ← Z_lift hu hN]
  exact Cascade.Quotient.tangent hb hu (zero_lt_one.trans_le hN) hC
    (Cascade.Y_series h hN) (Cascade.Z_series h hN) (Cascade.G_series h hN hb hu) hy

end DSQG.Power.Quotient
