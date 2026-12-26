/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Defs
import Mathlib.Tactic.FieldSimp

/-! # Nested time intervals at a common quadratic level -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Cascade

variable {β ν N M K : ℝ}

theorem omega_pos (β : ℝ) (hN : 0 < N) (hM : 0 < M) :
    0 < omega β N M := Real.sqrt_pos_of_pos (mul_pos hM (norm_pos β hN))

theorem omega_diag (β : ℝ) (hN : 0 < N) : omega β N N = N^β := by
  rw [omega,norm_identity β hN,Real.sqrt_sq (Real.rpow_nonneg hN.le β)]

theorem omega_sq (β : ℝ) (hN : 0 < N) (hM : 0 < M) :
    (omega β N M)^2 = M * normScale β N :=
  Real.sq_sqrt (mul_pos hM (norm_pos β hN)).le

theorem omega_lower (hb : 3/4 ≤ β) (hM : 1 ≤ M) (hle : M ≤ N) :
    M^β ≤ omega β N M := by
  have hp := zero_lt_one.trans_le hM
  rw [← omega_diag β hp]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp.le hle (by linarith only [hb])) hp.le)

theorem rate_pos (β : ℝ) (hn : 0 < ν) (hN : 0 < N) (hM : 0 < M) :
    0 < rate β ν N M := mul_pos hn (omega_pos β hN hM)

theorem rate_diag (β ν : ℝ) (hN : 0 < N) :
    rate β ν N N = ν * N^β := by rw [rate,omega_diag β hN]

theorem rate_mono (β : ℝ) (hn : 0 < ν) (hN : 0 < N) (h : K ≤ M) :
    rate β ν N K ≤ rate β ν N M :=
  mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (norm_pos β hN).le)) hn.le

theorem nested (β : ℝ) (hn : 0 < ν) (hN : 0 < N) (hK : 0 < K) :
    512 / rate β ν N (2*K) + 1 / rate β ν N K ≤ 512 / rate β ν N K := by
  have hp := rate_pos β hn hN hK
  have hr : rate β ν N (2*K) = Real.sqrt 2 * rate β ν N K := by
    unfold rate omega
    rw [mul_assoc (2:ℝ),Real.sqrt_mul (by norm_num)]
    ring
  rw [hr]
  have h2 : (4:ℝ)/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  field_simp
  linarith only [h2]

theorem comparison_pos (β : ℝ) (hN : 0 < N) (hM : 0 < M) :
    0 < comparison β N M := by
  have ho := omega_pos β hN hM
  unfold comparison
  positivity

theorem comparison_pow (hb : 0 < β) (hN : 0 < N) (hM : 0 < M) :
    (comparison β N M)^β = 4 * omega β N M :=
  Real.rpow_inv_rpow (mul_pos (by norm_num) (omega_pos β hN hM)).le hb.ne'

theorem comparison_ge (hb : 3/4 ≤ β) (hM : 1 ≤ M) (hle : M ≤ N) :
    M ≤ comparison β N M := by
  have hb0 : 0 < β := by linarith only [hb]
  have hp := zero_lt_one.trans_le hM
  have ho := omega_pos β (hp.trans_le hle) hp
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hp.le β)
    ((omega_lower hb hM hle).trans (show omega β N M ≤ 4 * omega β N M by linarith only [ho]))
    (inv_pos.mpr hb0).le
  rwa [Real.rpow_rpow_inv hp.le hb0.ne'] at he

theorem comparison_mono (hb : 0 < β) (hN : 0 < N) (h : K ≤ M) :
    comparison β N K ≤ comparison β N M := by
  apply Real.rpow_le_rpow (by positivity : 0 ≤ 4 * Real.sqrt (K * normScale β N))
    _ (inv_pos.mpr hb).le
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right h (norm_pos β hN).le)) (by norm_num)

theorem comparison_diag (hb : 3/4 ≤ β) (hN : 0 < N) :
    comparison β N N ≤ 16 * N := by
  have hb0 : 0 < β := by linarith only [hb]
  have hh : β⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hb0]; linarith
  rw [comparison,omega_diag β hN,Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_rpow_inv hN.le hb0.ne']
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num :
    (1:ℝ) ≤ 4) hh).trans_eq (by norm_num)) hN.le

theorem allowance_pos (β : ℝ) (hn : 0 < ν) (hN : 0 < N) :
    0 < allowance β ν N := div_pos (level_pos β hn hN) (by norm_num)

theorem factor_one : 1 < factor :=
  Real.one_lt_exp_iff.mpr (by positivity)

theorem factor_pos : 0 < factor := zero_lt_one.trans factor_one

theorem amplitude_pos (hn : 0 < ν) : 0 < amplitude ν :=
  div_pos (div_pos (small_pos hn) (by norm_num)) factor_pos

theorem amplitude_eq (β ν N : ℝ) :
    amplitude ν * normScale β N = allowance β ν N / factor := by
  unfold amplitude allowance capLevel
  ring

end DSQG.Floor
