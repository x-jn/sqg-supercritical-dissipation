/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Parameters
public import Sqg.Power.WindowBarrier
import Mathlib.Tactic.FieldSimp

/-! # Nested physical time intervals -/
@[expose] public section
noncomputable section
namespace DSQG.Power
variable {β ν N M K : ℝ}

theorem omega_diag (β : ℝ) (hN : 0 < N) : omega β N N = N^β :=
  Real.sqrt_mul_self (Real.rpow_nonneg hN.le β)

theorem rate_pos (β : ℝ) (hn : 0 < ν) (hN : 0 < N) (hM : 0 < M) :
    0 < rate β ν N M := mul_pos hn (Window.omega_positive β hM hN)

theorem rate_diag (β ν : ℝ) (hN : 0 < N) :
    rate β ν N N = ν * N^β := by rw [rate,omega_diag β hN]

theorem omega_mono (hb : 0 < β) (hN : 0 < N) (hK : 0 < K) (h : K ≤ M) :
    omega β N K ≤ omega β N M :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hK.le h hb.le)
    (Real.rpow_nonneg hN.le _))

theorem rate_mono (hb : 0 < β) (hn : 0 < ν) (hN : 0 < N) (hK : 0 < K) (h : K ≤ M) :
    rate β ν N K ≤ rate β ν N M :=
  mul_le_mul_of_nonneg_left (omega_mono hb hN hK h) hn.le

theorem nested (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hN : 0 < N) (hK : 0 < K) :
    2*width β / rate β ν N (2*K) + 1 / rate β ν N K ≤ 2*width β / rate β ν N K := by
  have hp := rate_pos β hn hN hK
  have ht := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) β
  have hr : rate β ν N (2*K) = Real.sqrt ((2:ℝ)^β) * rate β ν N K := by
    unfold rate omega
    rw [Real.mul_rpow (by norm_num) hK.le, mul_assoc ((2:ℝ)^β), Real.sqrt_mul ht.le]
    ring
  rw [hr]
  have hg := gap_pos hb
  have hw' := width_pos hb
  have hs : 1 + gap β/2 ≤ Real.sqrt ((2:ℝ)^β) := by
    apply Real.le_sqrt_of_sq_le
    rw [two_pow]
    nlinarith only [hg, mul_le_mul_of_nonneg_left (gap_le hu) hg.le]
  have hs' : Real.sqrt ((2:ℝ)^β) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [two_bound hu]⟩
  have hx : 2 ≤ width β * gap β := by
    rw [width]
    field_simp
    linarith only [gap_le hu]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hw'.le, hs', hx]

theorem comparison_pow (hb : 0 < β) (hN : 0 < N) (hM : 0 < M) :
    (comparison β N M)^β = (4 + 4/β) * omega β N M := by
  have := Window.omega_positive β hM hN
  exact Real.rpow_inv_rpow (by positivity) hb.ne'

theorem comparison_mono (hb : 0 < β) (hN : 0 < N) (hK : 0 < K) (h : K ≤ M) :
    comparison β N K ≤ comparison β N M := by
  have := Window.omega_positive β hK hN
  exact Real.rpow_le_rpow (by positivity : 0 ≤ (4+4/β) * omega β N K)
    (mul_le_mul_of_nonneg_left (omega_mono hb hN hK h) (by positivity)) (inv_pos.mpr hb).le

theorem comparison_diag (hb : 0 < β) (hN : 0 < N) :
    comparison β N N = stepRadius β * N := by
  rw [comparison,omega_diag β hN,Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_rpow_inv hN.le hb.ne']
  rfl

theorem stepRadius_ge (hb : 0 < β) : 1 ≤ stepRadius β :=
  Real.one_le_rpow (by linarith only [show 0 < 4/β from by positivity]) (by positivity)

theorem stepRadius_pos (hb : 0 < β) : 0 < stepRadius β :=
  zero_lt_one.trans_le (stepRadius_ge hb)

theorem factor_one (hb : 0 < β) : 1 < factor β := by
  have := width_pos hb
  exact Real.one_lt_exp_iff.mpr (by positivity)

theorem factor_pos (hb : 0 < β) : 0 < factor β := zero_lt_one.trans (factor_one hb)

theorem amplitude_pos (hb : 0 < β) (hn : 0 < ν) : 0 < amplitude β ν :=
  div_pos (div_pos (sq_pos_of_pos (size_pos hb hn))
    (mul_pos (by norm_num) (stepRadius_pos hb))) (factor_pos hb)

theorem amplitude_eq (β ν N : ℝ) :
    amplitude β ν * N^β = allowance β ν N / factor β := by
  unfold amplitude allowance level
  ring

end DSQG.Power
