/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE.Step
public import Sqg.Moments
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Galerkin energy identity

The test scalar is already supported in the box, so projection of the output
does not disturb transport cancellation. The squared norm therefore controls
every restart, independently of the number of time steps.
-/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinODE
open Set
open scoped NNReal

def boxMass (n : ℕ) (a : Field) : ℝ := ∑ k ∈ box n, ‖a k‖ ^ 2

theorem boxMass_cut (n : ℕ) (a : Field) : boxMass n (cut n a) = boxMass n a := by
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [cut, mem_box.mp hk]

theorem energy_box {n : ℕ} {a : Field} (ha : cut n a = a) (w : Mode → ℝ) :
    energy w a = ∑ k ∈ box n, w k * ‖a k‖ ^ 2 := by
  apply tsum_eq_sum
  intro k hk
  simp [outside_zero ha hk]

theorem boxMass_eq {n : ℕ} {a : Field} (ha : cut n a = a) :
    boxMass n a = mass a := by
  simp [mass, energy_box ha, boxMass]

theorem restrict_le {n : ℕ} {a b : Field} (h : boxMass n a ≤ boxMass n b) :
    ‖restrict n a‖ ≤ ((Real.sqrt (boxMass n b)).toNNReal : ℝ) := by
  apply le_trans _ (Real.le_coe_toNNReal _)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro k
  apply Real.le_sqrt_of_sq_le
  exact le_trans (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2)
    (fun i _ => sq_nonneg _) k.property) h

theorem inner_pair (x y : ℂ) : inner ℝ x y = pair x y := by
  change (y * star x).re = (star x * y).re
  rw [mul_comm]

theorem inner_rhs (β ν : ℝ) (a : Field) (k : Mode) :
    inner ℝ (a k) (rhs β ν a k) =
      pair (a k) (adv a a k) - ν * (radius k ^ β * ‖a k‖ ^ 2) := by
  rw [rhs, inner_sub_right, inner_pair, ← Complex.real_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, decayRate, mul_assoc]

variable {β ν s t r : ℝ} {n : ℕ} {f : History}

theorem box_cancellation {a : Field} (ha : cut n a = a) (hr : RealMeanZero a) :
    (∑ k ∈ box n, pair (a k) (adv a a k)) = 0 := by
  have h : Rapid a := ha ▸ rapid_cut n a
  rw [← adv_cancel h h hr]
  symm
  apply tsum_eq_sum
  intro k hk
  simp [pair, outside_zero ha hk]

theorem Segment.mass_deriv (hf : Segment β ν n s t f) (hr : r ∈ Icc s t) :
    HasDerivWithinAt (fun v => boxMass n (f v))
      (-2 * ν * massLoss β (f r)) (Icc s t) r := by
  have h : ∀ k ∈ box n, HasDerivWithinAt (fun v => ‖f v k‖ ^ 2)
      (2 * inner ℝ (f r k) (rhs β ν (f r) k)) (Icc s t) r := by
    intro k hk
    have hk' : cut n (rhs β ν (f r)) k = rhs β ν (f r) k := by
      simp [cut, mem_box.mp hk]
    exact hk' ▸ (hf.ode r hr k).norm_sq
  have hs := hf.support r hr
  have htotal : (∑ k ∈ box n, 2 * inner ℝ (f r k) (rhs β ν (f r) k)) =
      -2 * ν * massLoss β (f r) := by
    simp only [inner_rhs, ← Finset.mul_sum, Finset.sum_sub_distrib,
      box_cancellation hs (hf.reality r hr), massLoss, energy_box hs]
    ring
  rw [← htotal]
  exact HasDerivWithinAt.fun_sum (A := fun k v => ‖f v k‖ ^ 2) h

theorem Segment.mass_antitone (hf : Segment β ν n s t f) (hn : 0 ≤ ν) :
    AntitoneOn (fun r => boxMass n (f r)) (Icc s t) := by
  have hc : ContinuousOn (fun r => boxMass n (f r)) (Icc s t) :=
    fun _ hr => (hf.mass_deriv hr).continuousWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => -2 * ν * massLoss β (f r))
    (convex_Icc _ _) hc
  · exact fun _ hr => (hf.mass_deriv (interior_subset hr)).mono interior_subset
  · intro r hr
    have hs := hf.support r (interior_subset hr)
    apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hn)
    rw [massLoss, energy_box hs]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (Real.rpow_nonneg (radius_nonneg k) β) (sq_nonneg _)

end DSQG.GalerkinODE
