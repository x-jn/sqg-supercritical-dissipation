/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Layers
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Reference solutions on a line or a circle of frequencies

For every pair of active frequencies, the symmetrized interaction vanishes
if the vectors are parallel or have equal length. This property persists
under the fractional heat flow, including for infinite collinear supports.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set

def NoTransfer (a : Field) : Prop :=
  ∀ p q, a p ≠ 0 → a q ≠ 0 → wedge p q = 0 ∨ radius p = radius q

def heatFlow (β ν : ℝ) (a : Field) : History :=
  fun t k => (Real.exp (-(decayRate β ν k*t)) : ℂ) * a k

variable {β ν t S : ℝ} {a : Field}

theorem NoTransfer.vanish (hs : NoTransfer a) (ha : Rapid a) (k : Mode) :
    HasSum (interaction a a k) 0 := by
  have h := (ha.summable_interaction ha k).hasSum
  have h' := (Equiv.subLeft k).hasSum_iff.mpr h
  have hh : HasSum (fun p => -interaction a a k p) (adv a a k) := by
    refine h'.congr_fun ?_
    intro p
    symm
    change interaction a a k (k-p) = -interaction a a k p
    unfold interaction
    rw [sub_sub_cancel]
    by_cases hp : a p = 0
    · simp [hp]
    by_cases hq : a (k-p) = 0
    · simp [hq]
    have hw : wedge (k-p) p = - wedge p (k-p) := by unfold wedge; ring
    rcases hs p (k-p) hp hq with he|he
    · simp [coupling, hw, he]
    · rw [coupling, coupling, hw, he, neg_div, Complex.ofReal_neg]
      ring
  have hz : adv a a k = 0 := CharZero.eq_neg_self_iff.mp (hh.unique h.neg)
  exact hz ▸ (show HasSum (interaction a a k) (adv a a k) from h)

theorem NoTransfer.heat (hs : NoTransfer a) (β ν t : ℝ) :
    NoTransfer (heatFlow β ν a t) := by
  intro p q hp hq
  exact hs p q (fun h => hp (by simp [heatFlow,h])) (fun h => hq (by simp [heatFlow,h]))

private theorem heatFlow_bound (ha : Datum a) (hβ : 0 < β) (hn : 0 < ν)
    (ht : 0 ≤ t) (k : Mode) :
    ‖heatFlow β ν a t k‖ ≤ Real.exp (-(ν*t)) * ‖a k‖ := by
  by_cases hk : k = 0
  · simp [heatFlow, hk, ha.1.1]
  rw [heatFlow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hn.le (Real.one_le_rpow (one_le_radius hk) hβ.le)) ht

theorem NoTransfer.heat_solves (hs : NoTransfer a) (ha : Datum a)
    (hβ : 0 < β) (hn : 0 < ν) (hS : 0 < S) : Solves β ν a (heatFlow β ν a) S := by
  have hr : UniformRapid (heatFlow β ν a) S := by
    intro m
    refine ⟨_, ha.2 m, fun s ht k => mul_le_mul_of_nonneg_left ?_ (weight_nonneg m k)⟩
    exact (heatFlow_bound ha hβ hn ht.1 k).trans (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn.le ht.1))))
  refine ⟨hS, ?_, ?_, hr, ?_⟩
  · funext k
    simp [heatFlow]
  · intro t _
    exact ⟨by simp [heatFlow,ha.1.1], fun k => by
      simp only [heatFlow, decayRate, radius_neg, ha.1.2, Complex.star_def, map_mul,
        Complex.conj_ofReal]⟩
  · intro t ht k
    refine ⟨0, (hs.heat β ν t).vanish (hr.atTime ht) k, ?_⟩
    have h := (((hasDerivAt_id' t).const_mul (decayRate β ν k)).neg.exp.ofReal_comp).mul_const
      (a k)
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    · rfl
    · simp only [heatFlow, Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg, mul_one, zero_sub]
      ring

/-- Exact solutions of arbitrary size, usable as references for Decays.perturb. -/
theorem NoTransfer.decays (hs : NoTransfer a) (ha : Datum a)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    Decays β ν (∑' k, weight 1 k * ‖a k‖) (Real.sqrt (sob 5 a)) a := by
  have hf : Global β ν a (heatFlow β ν a) := fun S hS =>
    ⟨hs.heat_solves ha hβ hn hS, (hs.heat_solves ha hβ hn hS).unique hβ hu hn⟩
  have ht' (t : ℝ) (ht : 0 ≤ t) : Rapid (heatFlow β ν a t) :=
    (hf (t+1) (by linarith)).1.rapid.atTime ⟨ht, by linarith⟩
  refine ⟨_,hf,fun t ht => ?_,fun t ht => ?_⟩
  · refine hasSum_le (fun k => ?_) ((ht' t ht).summable_weight 1).hasSum
      ((ha.2.summable_weight 1).hasSum.mul_right (Real.exp (-(ν*t))))
    exact (mul_le_mul_of_nonneg_left (heatFlow_bound ha hβ hn ht k)
      (weight_nonneg 1 k)).trans_eq (by ring)
  · have hm : 0 ≤ sob 5 a := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hm]
    have hu' (b : Field) (hb : Rapid b) :=
      hb.energy_series (w := fun k => weight 5 k^2) (weight_square 5)
    refine hasSum_le (fun k => ?_) (hu' _ (ht' t ht)).hasSum
      ((hu' _ ha.2).hasSum.mul_right (Real.exp (-(ν*t))^2))
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (heatFlow_bound ha hβ hn ht k) 2)
      (sq_nonneg (weight 5 k))).trans_eq (by ring)

end DSQG
