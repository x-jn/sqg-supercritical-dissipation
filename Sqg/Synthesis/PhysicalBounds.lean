/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Quantitative bounds on the physical scalar and velocity

The first absolute Fourier moment controls both fields and both spatial
derivatives, with the maximum norm on the product space of coordinates.
-/

@[expose] public section
noncomputable section
namespace DSQG

variable {a b : Field} {A : ℝ}

theorem Rapid.abs_scalar_le (ha : Rapid a) (x : Point) :
    |scalar a x| ≤ ∑' k, ‖a k‖ := by
  have h : Summable (fun k => ‖a k * phase k x‖) := by
    simpa only [norm_mul, norm_phase, mul_one] using ha.summable_norm
  refine (Complex.abs_re_le_norm (synth a x)).trans ?_
  simpa only [synth, norm_mul, norm_phase, mul_one] using norm_tsum_le_tsum_norm h

private theorem coeff_component_le (j : ℤ) (k : Mode) (z : ℂ) (hj : |(j : ℝ)| ≤ radius k) :
    ‖Complex.I * (j : ℂ) * (z / (radius k : ℂ))‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg k)]
  by_cases hk : k = 0
  · simp [hk]
  have hpos := zero_lt_one.trans_le (one_le_radius hk)
  refine (mul_le_mul_of_nonneg_right hj (div_nonneg (norm_nonneg _) hpos.le)).trans ?_
  exact le_of_eq (mul_div_cancel₀ _ hpos.ne')

theorem norm_velX_le (a : Field) (k : Mode) : ‖velX a k‖ ≤ ‖a k‖ := by
  rw [velX, Pi.neg_apply, norm_neg]
  exact coeff_component_le _ _ _ (abs_snd_le_radius k)

theorem norm_velY_le (a : Field) (k : Mode) : ‖velY a k‖ ≤ ‖a k‖ :=
  coeff_component_le _ _ _ (abs_fst_le_radius k)

private theorem scalar_moment_estimate (ha : Rapid a) (hb : Rapid b)
    (hab : ∀ k, ‖b k‖ ≤ ‖a k‖)
    (hA : (∑' k, weight 1 k * ‖a k‖) ≤ A) (x : Point) :
    |scalar b x| ≤ A ∧ ‖fderiv ℝ (scalar b) x‖ ≤ 2 * A := by
  have h (k : Mode) : radius k * ‖b k‖ ≤ weight 1 k * ‖a k‖ :=
    mul_le_mul (by simp [weight]) (hab k) (norm_nonneg _) (weight_nonneg _ _)
  have bound {c : Field} (hc : Rapid c) (hbc : ∀ k, ‖c k‖ ≤ weight 1 k * ‖a k‖) :
      |scalar c x| ≤ A :=
    (hc.abs_scalar_le x).trans ((hc.summable_norm.tsum_le_tsum hbc
      (ha.summable_weight 1)).trans hA)
  have hs := bound hb fun k => (hab k).trans
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight _ _))
  have hx := bound hb.dx fun k => by
    rw [dx, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_right (abs_fst_le_radius _) (norm_nonneg _)).trans (h k)
  have hy := bound hb.dy fun k => by
    rw [dy, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_right (abs_snd_le_radius _) (norm_nonneg _)).trans (h k)
  have hA0 := (abs_nonneg _).trans hs
  refine ⟨hs, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  rw [hb.fderiv_scalar, two_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs (scalar _ _)]
    exact mul_le_mul hx (norm_fst_le _) (norm_nonneg _) hA0
  · rw [norm_mul, Real.norm_eq_abs (scalar _ _)]
    exact mul_le_mul hy (norm_snd_le _) (norm_nonneg _) hA0

theorem Datum.physical_bounds (ha : Datum a)
    (hA : (∑' k, weight 1 k * ‖a k‖) ≤ A) (x : Point) :
    |scalar a x| ≤ A ∧ ‖flow a x‖ ≤ A ∧
      ‖fderiv ℝ (scalar a) x‖ ≤ 2 * A ∧ ‖fderiv ℝ (flow a) x‖ ≤ 2 * A := by
  have hs := scalar_moment_estimate ha.2 ha.2 (fun _ => le_rfl) hA x
  have hx := scalar_moment_estimate ha.2 ha.velX.2 (norm_velX_le _) hA x
  have hy := scalar_moment_estimate ha.2 ha.velY.2 (norm_velY_le _) hA x
  refine ⟨hs.1, ?_, hs.2, ?_⟩
  · rw [Prod.norm_def]
    exact max_le hx.1 hy.1
  · unfold flow
    rw [(ha.velX.2.differentiable_scalar x).fderiv_prodMk (ha.velY.2.differentiable_scalar x),
      ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le hx.2 hy.2

end DSQG
