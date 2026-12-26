/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientLattice

/-!
# Scale-sensitive Hamiltonian estimate for the nonlinear residual

On a mass ball the squared inverse half-derivative norm of the SQG
right hand side grows at most linearly in the third Fourier moment.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Rayleigh

variable {a : Field} {β ν L B M : ℝ}

private def V (a : Field) (k p : Mode) : ℝ :=
  ‖a p‖ * (radius (k-p) * ‖a (k-p)‖^2)

private theorem V_nn (a : Field) (k p : Mode) : 0 ≤ V a k p :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (radius_nonneg _) (sq_nonneg _))

private theorem conv_one (ha : Rapid a) :
    HasSum (fun k => ∑' p, V a k p) (absSum a * momentOne a) ∧
      ∀ k, Summable (V a k) := by
  have ht := ha.summable_norm.hasSum.mul (sum_one ha)
    (ha.summable_norm.mul_of_nonneg (sum_one ha).summable (fun k => norm_nonneg _)
      (fun k => mul_nonneg (radius_nonneg k) (sq_nonneg _)))
  have hv : HasSum (fun kp : Mode × Mode => V a kp.1 kp.2) (absSum a * momentOne a) :=
    splitFreq.hasSum_iff.mpr ht
  exact ⟨hv.prod_fiberwise (fun k => (hv.summable.prod_factor k).hasSum),
    fun k => hv.summable.prod_factor k⟩

private theorem split_interaction (a : Field) (k p : Mode) :
    ‖interaction a a k p‖ ≤ Real.sqrt (radius k * ‖a p‖) * Real.sqrt (V a k p) := by
  have hr := radius_nonneg k
  have h₁ : |coupling p (k-p)| ≤ radius k := by
    simpa only [add_sub_cancel] using coupling_output p (k-p)
  have h₂ := abs_coupling_le p (k-p)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (V_nn a k p),
    interaction,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,V]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (abs_nonneg _) hr)
    (mul_nonneg (sq_nonneg ‖a p‖) (sq_nonneg ‖a (k-p)‖))]

private theorem output_one (ha : Rapid a) (k : Mode) :
    ‖adv a a k‖^2 ≤ radius k * absSum a * (∑' p, V a k p) := by
  have h := ha.summable_norm.hasSum.mul_left (radius k)
  have hs := (conv_one ha).2 k
  have hl (p : Mode) := mul_nonneg (radius_nonneg k) (norm_nonneg (a p))
  have hr := mul_nonneg (radius_nonneg k) (absSum_nn a)
  have hnorm : ‖adv a a k‖ ≤ Real.sqrt (radius k * absSum a) * Real.sqrt (∑' p, V a k p) := by
    refine le_of_tendsto (ha.summable_interaction ha k).hasSum.norm ?_
    refine Filter.Eventually.of_forall ?_
    intro s
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p _ => split_interaction a k p)).trans
      ((Real.sum_sqrt_mul_sqrt_le s hl (V_nn a k)).trans ?_))
    have hsum := h.summable.sum_le_tsum s (fun p _ => hl p)
    rw [h.tsum_eq] at hsum
    exact mul_le_mul (Real.sqrt_le_sqrt hsum)
      (Real.sqrt_le_sqrt (hs.sum_le_tsum s (fun p _ => V_nn a k p))) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (tsum_nonneg (V_nn a k))]

theorem adv_ham_one (ha : Datum a) :
    ham (adv a a) ≤ absSum a ^ 2 * momentOne a := by
  rw [sq,mul_assoc]
  refine hasSum_le ?_ (ham_sum (datum_adv ha ha).2) ((conv_one ha.2).1.mul_left (absSum a))
  intro k
  refine (mul_le_mul_of_nonneg_left (output_one ha.2 k)
    (inv_nonneg.mpr (radius_nonneg _))).trans ?_
  rw [mul_assoc (radius k), ← mul_assoc]
  refine mul_le_of_le_one_left (mul_nonneg (absSum_nn a) (tsum_nonneg (V_nn a k))) ?_
  by_cases hr : radius k = 0
  · simp [hr]
  rw [inv_mul_cancel₀ hr]

theorem damp_ham_one (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    ham (damp β ν a) ≤ ν^2 * momentOne a := by
  refine hasSum_le ?_ (ham_sum (datum_damp ha hb hu ν).2) ((sum_one ha.2).mul_left (ν^2))
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hp : radius k ^ β ≤ radius k :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_radius hk) hu).trans_eq (Real.rpow_one _)
  simp only [damp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    decayRate]
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hr.le β) hp 2
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg ν) (sq_nonneg ‖a k‖))]

def residualCost (ν B M : ℝ) : ℝ := 2 * ((81+M+B)^2 + ν^2) * (81+M+B)

theorem residualCost_nn (ν : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) : 0 ≤ residualCost ν B M := by
  unfold residualCost
  positivity

theorem rhs_one (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) (hL : 1 ≤ L)
    (hm : mass a ≤ M) (hy : momentThree a ≤ B * L^3) (hB : 0 ≤ B) :
    ham (rhs β ν a) ≤ residualCost ν B M * L^3 := by
  have hl := zero_lt_one.trans_le hL
  have hm' := (mass_nonneg a).trans hm
  have hc : 0 < 81 + M + B := by positivity
  have ht : (L^2)⁻¹ * momentThree a ≤ B*L :=
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (L^2)⁻¹)).trans_eq (by field_simp)
  have hs : absSum a ≤ (81+M+B) * L := by
    linarith only [absSum_bound ha.2 hL,ht,mul_le_mul_of_nonneg_right hm hl.le]
  have h₁ : momentOne a ≤ (81+M+B)*L := by
    linarith only [one_bound ha.2 hL,ht,mul_le_mul_of_nonneg_right hm hl.le,hl]
  have h₂ : absSum a ^ 2 + ν^2 ≤ ((81+M+B)^2 + ν^2)*L^2 := by
    linarith only [pow_le_pow_left₀ (absSum_nn _) hs 2,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hL) (sq_nonneg ν)]
  refine (ham_sub (datum_adv ha ha) (datum_damp ha hb hu ν)).trans ?_
  have hupper := mul_le_mul h₂ h₁ (one_nn _) (by positivity)
  unfold residualCost
  linarith only [hupper,adv_ham_one ha,damp_ham_one ha hb hu ν]

end DSQG.Cascade.Quotient
