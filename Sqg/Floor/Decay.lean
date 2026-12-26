/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Static
public import Sqg.Floor.Scales

/-! # From a bound on the negative moment to a uniform smoothing estimate -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set Cascade

variable {N M ν β S t x : ℝ} {a : Field} {f : History}

theorem gradient {a : Field} (ha : Rapid a) (hn : 0 < ν)
    (hN : 0 < N) (hM : 1 ≤ M) (h : U M a ≤ allowance β ν N) :
    1024 * grad M a ≤ rate β ν N M := by
  have hp := zero_lt_one.trans_le hM
  have ho := omega_pos β hN hp
  have hs : Real.sqrt (M * U M a) ≤ (ν / 2^32) * omega β N M := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,omega_sq β hN hp]
    have hl := level_pos β hn hN
    have hc : U M a ≤ capLevel β ν N := h.trans (by unfold allowance; linarith only [hl])
    exact (mul_le_mul_of_nonneg_left hc hp.le).trans_eq (by unfold capLevel small; ring)
  unfold rate
  linarith only [grad_U ha hM,hs,mul_pos hn ho]

theorem comparison_cost (hb : 3/4 ≤ β) (hN : 0 < N) (hM : 0 < M)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    4 * omega β N M / x ≤ (comparison β N M / x^2)^β := by
  have hb0 : 0 < β := by linarith only [hb]
  have hr := comparison_pos β hN hM
  have ho := omega_pos β hN hM
  rw [Real.div_rpow hr.le (by positivity), comparison_pow hb0 hN hM]
  have hx' : (x^2)^β ≤ x := by
    rw [← Real.rpow_natCast_mul hx.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hx hx1
      (show 1 ≤ ((2:ℕ):ℝ)*β by norm_num; linarith only [hb])).trans_eq (Real.rpow_one _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hx'

theorem decay (ha : Rapid a) (hb : 3/4 ≤ β) (hu : β ≤ 1)
    (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N) (hx : 0 < x) (hx1 : x ≤ 1)
    (h : U M a ≤ allowance β ν N)
    (hc : x^2 * Y M a = 2 * comparison β N M * allowance β ν N / M) :
    4 * rate β ν N M / x * Y M a ≤ 2 * ν * D β M a := by
  have hb0 : 0 < β := by linarith only [hb]
  have hp := zero_lt_one.trans_le hM
  have hn' := hp.trans_le hm
  have hr := comparison_pos β hn' hp
  let L := comparison β N M / x^2
  have hl : M ≤ L := (comparison_ge hb hM hm).trans
    (le_div_self hr.le (by positivity) (pow_le_one₀ hx.le hx1))
  have hz : 2 * L * Z M a ≤ Y M a := by
    apply le_of_mul_le_mul_left _ (show 0 < M*x^2 by positivity)
    calc
      _ = 2 * comparison β N M * U M a := by unfold U L; field_simp
      _ ≤ 2 * comparison β N M * allowance β ν N :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [mul_assoc M, hc, mul_div_cancel₀ _ hp.ne']
  have hd := D_compare ha hb0 hu hM hl
  have hL : 0 < L := hp.trans_le hl
  have hd' : L^β * Y M a ≤ 2 * D β M a := by
    linarith only [hd, mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hL.le β)]
  have hs := comparison_cost hb hn' hp hx hx1
  change 4 * omega β N M / x ≤ L^β at hs
  unfold rate
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [mul_le_mul_of_nonneg_left hd' hn.le,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hn.le (Y_nonneg hM a))]

end DSQG.Floor
