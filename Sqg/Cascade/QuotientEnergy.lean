/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientResidual

/-!
# Hamiltonian distance from a frozen, truncated comparison field
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Rayleigh

variable {a b e : Field} {β ν K N r : ℝ}

theorem ham_nn (a : Field) : 0 ≤ ham a :=
  tsum_nonneg (fun _ => mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))

theorem ham_sub (ha : Datum a) (hb : Datum b) :
    ham (a-b) ≤ 2 * (ham a + ham b) := by
  refine hasSum_le ?_ (ham_sum (datum_sub ha hb).2)
    (((ham_sum ha.2).add (ham_sum hb.2)).mul_left 2)
  intro k
  rw [Pi.sub_apply, ← mul_add, mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (radius_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖a k‖ - ‖b k‖)]

theorem ham_damp (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    ham (damp β ν a) ≤ ν^2 * sob 1 a := by
  refine le_trans (ham_le_mass (datum_damp ha hb hu ν).2) ?_
  refine hasSum_le ?_ (mass_sum (datum_damp ha hb hu ν).2)
    ((ha.2.energy_series (w:=fun k => weight 1 k ^ 2) (weight_square 1)).hasSum.mul_left (ν^2))
  intro k
  simp only [damp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    decayRate, weight, pow_one]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg (radius_nonneg k) _) (radius_pow_bound hb hu k) 2)
    (sq_nonneg _)) (sq_nonneg _)

theorem ham_rhs (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    ham (rhs β ν a) ≤ 2 * (4*latticeCost * sob 1 a ^ 2 + ν^2 * sob 1 a) :=
  (ham_sub (datum_adv ha ha) (datum_damp ha hb hu ν)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (adv_ham_bound ha) (ham_damp ha hb hu ν))
      (by norm_num))

private theorem work_young (ha : Rapid a) (he : Rapid e) (hr : 0 < r) :
    r * work (fun k => (radius k)⁻¹) a e ≤ r^2 * ham a + ham e := by
  obtain ⟨u,hu,h⟩ := (const_rapid ha 0).pair_majorant (const_rapid he 0)
    (w:=fun k => (radius k)⁻¹) (m:=0) (by simpa only [weight,pow_zero] using inv_radius_abs_le)
  have hs : Summable (fun k => (radius k)⁻¹ * pair (a k) (e k)) :=
    hu.of_norm_bounded (h 0 (Set.left_mem_Icc.mpr le_rfl))
  refine hasSum_le ?_ ((hs.hasSum.mul_left 2).mul_left r)
    (((ham_sum ha).mul_left (r^2)).add (ham_sum he))
  intro k
  have h₁ : pair (a k) (e k) ≤ ‖a k‖ * ‖e k‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  have h₂ : r * (2 * pair (a k) (e k)) ≤ r^2 * ‖a k‖^2 + ‖e k‖^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hr.le, sq_nonneg (r * ‖a k‖ - ‖e k‖)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr (radius_nonneg k))]

private theorem loss_ratio (hb : 0 < β) (hu : β ≤ 1) (hN : 0 < N) (hr : 0 ≤ r) :
    r⁻¹ * r ^ β ≤ N ^ β * r⁻¹ + N ^ β / N := by
  rcases le_total r N with h|h
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr h hb.le)
      (inv_nonneg.mpr hr)).trans (le_add_of_nonneg_right (by positivity))
  have hp := hN.trans_le h
  have hpow := Real.rpow_le_rpow_of_nonpos hN h (sub_nonpos.mpr hu)
  rw [Real.rpow_sub hp, Real.rpow_sub hN, Real.rpow_one, Real.rpow_one] at hpow
  rw [mul_comm, ← div_eq_mul_inv]
  exact hpow.trans (le_add_of_nonneg_left (by positivity))

theorem hamLoss_compare (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 0 < N) :
    hamLoss β a ≤ N ^ β * ham a + N ^ β / N * mass a := by
  refine hasSum_le ?_ (hamLoss_sum ha hb hu)
    (((ham_sum ha).mul_left (N ^ β)).add ((mass_sum ha).mul_left (N ^ β / N)))
  intro k
  rw [← mul_assoc (N ^ β), ← add_mul]
  exact mul_le_mul_of_nonneg_right (loss_ratio hb hu hN (radius_nonneg k)) (sq_nonneg _)

def rate (ν K : ℝ) : ℝ := 2*K + 2*ν + 2*ν*K + 1

theorem rate_pos (hn : 0 < ν) (hK : 0 ≤ K) : 0 < rate ν K := by unfold rate; positivity

theorem frozen_slope (ha : Datum a) (hb : Datum b) (he : Rapid e)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) (hN : 1 ≤ N) (hK : 0 ≤ K)
    (h₁ : firstMom b ≤ K * N ^ β) (h₂ : ham e ≤ K * N ^ (2*β-1)) (h₃ : mass (a-b) ≤ K) :
    -(rate ν K * N ^ β) * (ham (a-b) + 1/N) ≤ perturbedHam β ν b a e := by
  have hN' := zero_lt_one.trans_le hN
  have hR := Real.rpow_pos_of_pos hN' β
  have hβ' : 0 < β := by linarith only [hβ]
  have hH := ham_nn (a-b)
  have he' : ham e ≤ N ^ β * (N ^ β / N * K) := by
    refine h₂.trans_eq ?_
    rw [Real.rpow_sub hN',Real.rpow_one,two_mul,Real.rpow_add hN']
    ring
  have hw : work (fun k => (radius k)⁻¹) (a-b) e ≤ N ^ β * ham (a-b) + N ^ β / N * K := by
    apply le_of_mul_le_mul_left _ hR
    refine (work_young (datum_sub ha hb).2 he hR).trans ?_
    linarith only [he']
  have hl := (hamLoss_compare (datum_sub ha hb).2 hβ' hu hN').trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (div_nonneg hR.le hN'.le)))
  have hs := ham_slope_ge (β:=β) (ν:=ν) hb ha h₁
  have hr := div_nonneg hR.le hN'.le
  have hh := mul_nonneg hR.le hH
  unfold perturbedHam rate
  simp only [div_eq_mul_inv] at hl hw hr ⊢
  linarith only [hs, hw, mul_le_mul_of_nonneg_left hl hn.le, mul_nonneg hK hh,
    mul_nonneg hn.le (mul_nonneg hK hh), hr, mul_nonneg hn.le hr, mul_nonneg hK hr]

end DSQG.Cascade.Quotient
