/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.WindowBarrier
public import Sqg.Power.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Smoothing of the capped energy from the truncated Hamiltonian -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set

variable {β ν M N L x S : ℝ} {a : Field} {f : History}

namespace Window

private theorem dissipation_split (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hM : 1 ≤ M) (hl : M ≤ L) :
    L^β * (Y β M a - L * Z β M a) ≤ D β M a := by
  have h₀ := zero_le_one.trans hM
  have hl₀ := h₀.trans hl
  refine hasSum_le (fun k => ?_)
    (((Y_series ha hb hu hM).hasSum.sub ((Z_series ha hb hu hM).hasSum.mul_left L)).mul_left (L^β))
    (D_series ha hb hu hM).hasSum
  rw [← mul_assoc L, ← sub_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases le_total (radius k) L with h | h
  · have hp := (zero_lt_one.trans_le hM).trans_le (le_max_right (radius k) M)
    have hw : w β M k ≤ L * v β M k := by
      calc
        _ = max (radius k) M * v β M k := by rw [v,mul_div_cancel₀ _ hp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (max_le h hl) (v_nonneg β h₀ k)
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hl₀ β)
      (sub_nonpos.mpr hw)).trans
        (mul_nonneg (w_nonneg β h₀ k) (Real.rpow_nonneg (radius_nonneg k) β))
  · calc
      _ ≤ L^β * w β M k := mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg hl₀ (v_nonneg β h₀ k))) (Real.rpow_nonneg hl₀ _)
      _ ≤ radius k ^ β * w β M k :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hl₀ h hb.le) (w_nonneg β h₀ k)
      _ = _ := mul_comm _ _

/-- At a positive contact the splitting frequency is the comparison
radius divided by the time weight. Its β-power therefore grows as
the inverse elapsed time for every β in the stated range. -/
private theorem loss_at_contact (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N) (hx : 0 < x) (hx1 : x ≤ 1)
    (h : U β M a ≤ allowance β ν N)
    (hc : x^β⁻¹ * Y β M a = 2 * comparison β N M * allowance β ν N / M) :
    (4 + 4*β⁻¹) * rate β ν N M / x * Y β M a ≤ 2 * ν * D β M a := by
  have hp := zero_lt_one.trans_le hM
  have hN := hp.trans_le hm
  have hr := comparison_positive hb hp hN
  have hx' := Real.rpow_pos_of_pos hx β⁻¹
  let L := comparison β N M / x^β⁻¹
  have hl : M ≤ L := (comparison_lower hb hp hm).trans
    (le_div_self hr.le hx' (Real.rpow_le_one hx.le hx1 (inv_pos.mpr hb).le))
  have hz : 2 * L * Z β M a ≤ Y β M a := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hx')
    calc
      _ = 2 * comparison β N M * U β M a := by unfold U L; field_simp
      _ ≤ 2 * comparison β N M * allowance β ν N :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [mul_assoc M, hc, mul_div_cancel₀ _ hp.ne']
  have hd := dissipation_split ha hb hu hM hl
  have hL : 0 < L := hp.trans_le hl
  have hd' : L^β * Y β M a ≤ 2 * D β M a := by
    linarith only [hd,mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hL.le β)]
  have hcost : L^β = (4 + 4*β⁻¹) * omega β N M / x := comparison_cost hb hp hN hx
  rw [hcost] at hd'
  unfold rate
  simp only [div_eq_mul_inv] at hd' ⊢
  linarith only [mul_le_mul_of_nonneg_left hd' hn.le]

end Window

/-- The window bound uses no control on the initial positive-order
energy at this cutoff. Only the smaller Hamiltonian and the low
gradient enter the assumptions on the time interval. -/
theorem smooth_window (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N) (hs : S = 1 / rate β ν N M)
    (hsmall : ∀ t ∈ Icc 0 S, U β M (f t) ≤ allowance β ν N)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * Cascade.grad M (f t) ≤ rate β ν N M) :
    Y β M (f S) ≤ 2 * comparison β N M * allowance β ν N / M := by
  subst S
  have hp := zero_lt_one.trans_le hM
  have hN := hp.trans_le hm
  have hA : 0 < rate β ν N M := mul_pos hn (Window.omega_positive β hp hN)
  have hr := Window.comparison_positive hb hp hN
  have hk := Window.allowance_positive hb hn hN
  apply Window.bound hA (by positivity) (inv_pos.mpr hb) (Y_cont hf hb hu hM)
  intro t ht hc
  have hx := mul_pos hA ht.1
  have hx1 := (lt_div_iff₀' hA).mp ht.2
  have htc := Ioo_subset_Icc_self ht
  have hd := (hf.datum_at htc).2
  obtain ⟨d,hd',hle⟩ := upper_deriv hf hb hu hM ht (hg t ht)
  exact ⟨d,hd',by
    linarith only [hle,Window.loss_at_contact hd hb hu hn hM hm hx hx1.le (hsmall t htc) hc]⟩

end DSQG.Power
