/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Static
public import Sqg.Power.Window
public import Sqg.Power.Quotient
public import Sqg.Lifespan

/-! # A common loss factor for every nested interval -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set
variable {β ν N M S : ℝ} {a : Field} {f : History}

theorem smooth (hf : Solves β ν a f (1 / rate β ν N M))
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N)
    (h : ∀ t ∈ Icc 0 (1 / rate β ν N M), U β M (f t) ≤ allowance β ν N) :
    Y β M (f (1 / rate β ν N M)) ≤ 2 * comparison β N M * allowance β ν N / M :=
  smooth_window hf hb hu hn hM hm rfl h fun t ht =>
    gradient (hf.datum_at (Ioo_subset_Icc_self ht)).2 hb hu hn
      (zero_lt_one.trans_le (hM.trans hm)) hM (h t (Ioo_subset_Icc_self ht))

theorem factor_bound (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hM : 0 < M) (hN : 0 < N) (hS : 0 < S)
    (hs : rate β ν N M * S ≤ 2 * width β) :
    Real.exp ((rate β ν N M + 2 * ν * (64 * comparison β N M *
      Real.exp (2 * rate β ν N M * S)) ^ β) * S) ≤ factor β := by
  have hr := Window.comparison_positive hb hM hN
  have ho := Window.omega_positive β hM hN
  have hw := width_pos hb
  let E := Real.exp (4 * width β)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.exp (2 * rate β ν N M * S) ≤ E :=
    Real.exp_le_exp.mpr (by linarith only [hs])
  have h1 : 1 ≤ 64 * E := by linarith only [hE]
  have h2 : (64 * E)^β ≤ 64 * E :=
    (Real.rpow_le_rpow_of_exponent_le h1 hu).trans_eq (Real.rpow_one _)
  have h3 : (64 * comparison β N M * Real.exp (2 * rate β ν N M * S))^β ≤
      (64 * E) * ((4 + 4/β) * omega β N M) := by
    rw [mul_right_comm (64:ℝ), Real.mul_rpow (by positivity) hr.le, comparison_pow hb hN hM]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64)) hb.le).trans h2) (by positivity)
  apply Real.exp_le_exp.mpr
  have h4 := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ E * (4 + 4/β) by unfold E; positivity)
  unfold rate at hs h3 h4 ⊢
  unfold E at h3 h4
  linarith only [hs,h4,mul_le_mul_of_nonneg_right h3 (mul_pos hn hS).le]

theorem last_value (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N)
    (hs : rate β ν N M * S ≤ 2 * width β)
    (h : ∀ t ∈ Icc 0 S, U β M (f t) ≤ allowance β ν N)
    (hi : Y β M a ≤ 64 * comparison β N M * Z β M a) :
    U β M a ≤ factor β * U β M (f S) := by
  have hp := zero_lt_one.trans_le hM
  have hN := hp.trans_le hm
  have hA := rate_pos β hn hN hp
  have hr := Window.comparison_positive hb hp hN
  have hc : M ≤ 64 * comparison β N M := by
    linarith only [Window.comparison_lower hb hp hm,hr]
  have hg : ∀ t ∈ Ioo 0 S, 1024 * Cascade.grad M (f t) ≤ rate β ν N M :=
    fun t ht => gradient (hf.datum_at (Ioo_subset_Icc_self ht)).2 hb hu hn hN hM
      (h t (Ioo_subset_Icc_self ht))
  have hz := (Z_lower hf hb hu hn hM hA (hp.trans_le hc) hc hg hi).trans
    (mul_le_mul_of_nonneg_right (factor_bound hb hu hn hp hN hf.pos hs) (Z_nonneg hM _))
  exact (mul_le_mul_of_nonneg_left hz hp.le).trans_eq (mul_left_comm _ _ _)

end DSQG.Power
