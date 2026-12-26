/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Decay
public import Sqg.Floor.Window

/-! # Estimates for forward intervals of two lengths -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set Cascade

variable {N M ν β S T s t : ℝ} {a : Field} {f : History}

theorem smooth (hf : Solves β ν a f (1 / rate β ν N M))
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N)
    (hs : ∀ t ∈ Icc 0 (1 / rate β ν N M), U M (f t) ≤ allowance β ν N) :
    Y M (f (1 / rate β ν N M)) ≤ 2 * comparison β N M * allowance β ν N / M := by
  have hb0 : 0 < β := by linarith only [hb]
  have hp := zero_lt_one.trans_le hM
  have hN := hp.trans_le hm
  have hA := rate_pos β hn hN hp
  have hr := comparison_pos β hN hp
  have hk := allowance_pos β hn hN
  apply window_bound hA (by positivity) (Y_cont hf hb0 hu hM)
  intro t ht hc
  have hx := mul_pos hA ht.1
  have hx1 := (lt_div_iff₀' hA).mp ht.2
  have htc := Ioo_subset_Icc_self ht
  have hd := (hf.datum_at htc).2
  have hg := gradient hd hn hN hM (hs t htc)
  obtain ⟨d,hd',hle⟩ := upper_deriv hf hb0 hu hM ht hg
  exact ⟨d,hd',by
    linarith only [hle,decay hd hb hu hn hM hm hx hx1.le (hs t htc) hc]⟩

theorem factor_bound (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hM : 0 < M) (hN : 0 < N) (hS : 0 < S)
    (hs : rate β ν N M * S ≤ 512) :
    Real.exp ((rate β ν N M + 2 * ν * (32 * comparison β N M *
      Real.exp (2 * rate β ν N M * S)) ^ β) * S) ≤ factor := by
  have hr := comparison_pos β hN hM
  have ho := omega_pos β hN hM
  have he : Real.exp (2 * rate β ν N M * S) ≤ Real.exp 1024 :=
    Real.exp_le_exp.mpr (by linarith only [hs])
  have h1 : 1 ≤ 32 * Real.exp 1024 := by
    have hh : 1 ≤ Real.exp 1024 := Real.one_le_exp_iff.mpr (by norm_num)
    linarith only [hh]
  have h2 : (32 * Real.exp 1024)^β ≤ 32 * Real.exp 1024 :=
    (Real.rpow_le_rpow_of_exponent_le h1 hu).trans_eq (Real.rpow_one _)
  have h3 : (32 * comparison β N M * Real.exp (2 * rate β ν N M * S))^β ≤
      (32 * Real.exp 1024) * (4 * omega β N M) := by
    rw [mul_right_comm (32:ℝ), Real.mul_rpow (by positivity) hr.le, comparison_pow hb hN hM]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 32)) hb.le).trans h2) (by positivity)
  apply Real.exp_le_exp.mpr
  have h4 := mul_le_mul_of_nonneg_left hs (Real.exp_pos 1024).le
  unfold rate at hs h3 h4 ⊢
  linarith only [hs,h4,mul_le_mul_of_nonneg_right h3 (mul_pos hn hS).le]

theorem last_value (hf : Solves β ν a f S)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N)
    (hs : rate β ν N M * S ≤ 512)
    (h : ∀ t ∈ Icc 0 S, U M (f t) ≤ allowance β ν N)
    (hi : Y M a ≤ 32 * comparison β N M * Z M a) :
    U M a ≤ factor * U M (f S) := by
  have hb0 : 0 < β := by linarith only [hb]
  have hp := zero_lt_one.trans_le hM
  have hN := hp.trans_le hm
  have hA := rate_pos β hn hN hp
  have hr := comparison_pos β hN hp
  have hc : M ≤ 32 * comparison β N M := by linarith only [comparison_ge hb hM hm,hr]
  have hg : ∀ t ∈ Ioo 0 S, 1024 * grad M (f t) ≤ rate β ν N M :=
    fun t ht => gradient (hf.datum_at (Ioo_subset_Icc_self ht)).2 hn hN hM
      (h t (Ioo_subset_Icc_self ht))
  have hz := (Z_lower hf hb0 hu hn hM hA (hp.trans_le hc) hc hg hi).trans
    (mul_le_mul_of_nonneg_right (factor_bound hb0 hu hn hp hN hf.pos hs) (Z_nonneg hM _))
  exact (mul_le_mul_of_nonneg_left hz hp.le).trans_eq (mul_left_comm _ _ _)

end DSQG.Floor
