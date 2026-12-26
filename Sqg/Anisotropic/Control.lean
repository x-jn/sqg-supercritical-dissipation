/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Weights
public import Sqg.GalerkinODE
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! # Passage from a weighted sum of Fourier amplitudes to physical Sobolev bounds -/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic
open Set GalerkinODE Weights
variable {L n : ℕ} {a : Field} {P t β ν : ℝ}

private theorem sob_box_le {b : Field} {m : ℕ} {B : ℝ} (hs : cut n b = b)
    (h : (∑ k ∈ box n, weight m k * ‖b k‖) ≤ B) : sob m b ≤ B ^ 2 := by
  have hx : ∀ k ∈ box n, 0 ≤ weight m k * ‖b k‖ :=
    fun k _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
  rw [sob, energy_box hs]
  simp only [← mul_pow]
  exact (Finset.sum_sq_le_sq_sum_of_nonneg hx).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg hx) h 2)

theorem control_low (hL : 2 ≤ L) (hp : 0 < P) (ht : t ≤ finish L P)
    (ha : cut n a = a) (hc : (∑ k ∈ box n, cost L P t k * ‖a k‖) ≤ P / 2^48) :
    sob 3 a ≤ ((L : ℝ)^3 * (P / 2^48))^2 := by
  apply sob_box_le ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (L : ℝ)^3))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (low hL hp ht k) (norm_nonneg _)

theorem control_last (hL : 2 ≤ L) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : cut n a = a)
    (hc : (∑ k ∈ box n, cost L (speed β ν L) (finish L (speed β ν L)) k * ‖a k‖)
      ≤ speed β ν L / 2^48) : sob 5 a ≤ (ν / 2^30)^2 := by
  have hp := speed_pos hL hn β
  apply sob_box_le ha
  apply le_of_mul_le_mul_left _ (pos hL)
  rw [Finset.mul_sum]
  refine le_trans ?_ (hc.trans ?_)
  · apply Finset.sum_le_sum
    intro k _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (last hL hp k) (norm_nonneg _)
  · have hx : (L : ℝ)^β ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le (large hL).le hu
    unfold speed
    linarith only [mul_le_mul_of_nonneg_left hx hn.le, mul_nonneg (pos hL).le hn.le]

/-- The endpoint inequality on one pair, after paying the analytic weight. -/
theorem control_pair (hL : 2 ≤ L) (hp : 0 < P) (ht : t ≤ finish L P) (p q : Mode)
    (hs : factor L (boost P t) (p+q) * |coupling p q + coupling q p| ≤
      2^20 * ((boost P t)⁻¹ + (L : ℝ)⁻¹) * (width L p + width L q) *
        factor L (boost P t) p * factor L (boost P t) q) :
    P / 2^48 * cost L P t (p+q) * |coupling p q + coupling q p| ≤
      (loss L P t p + loss L P t q) * cost L P t p * cost L P t q := by
  have hc := combined hL hp ht p q
  have hf := fp L (bp P t) (p+q)
  have ha := mul_nonneg hf.le (abs_nonneg (coupling p q + coupling q p))
  have hh := mul_le_mul hs hc (Real.exp_pos _).le (ha.trans hs)
  have hq := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ P / 2^48)
  have hd := mul_nonneg (add_nonneg (loss_pos L hp t p).le (loss_pos L hp t q).le)
    (mul_nonneg (cost_pos L P t p).le (cost_pos L P t q).le)
  unfold cost loss at hd ⊢
  linarith only [hq, hd]

end DSQG.Anisotropic

