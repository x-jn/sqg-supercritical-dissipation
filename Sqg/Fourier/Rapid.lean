/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Base
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# Rapid decay from smoothness

Periodic integration by parts is applied in the second variable.
A swap of the two coordinates gives the same bound in the first variable.
The weighted ℓ¹ conclusion uses a summable weight on the full lattice.
-/

@[expose] public section
noncomputable section
namespace DSQG

open MeasureTheory Set Square
open scoped ContDiff

theorem TorusPeriodic.fst {E : Type*} {f : Point → E} (hf : TorusPeriodic f) (y : ℝ) :
    Function.Periodic (fun x => f (x,y)) torusPeriod := by
  intro x
  simpa using hf (x,y) (1,0)

theorem TorusPeriodic.snd {E : Type*} {f : Point → E} (hf : TorusPeriodic f) (x : ℝ) :
    Function.Periodic (fun y => f (x,y)) torusPeriod := by
  intro y
  simpa using hf (x,y) (0,1)

theorem TorusPeriodic.swap {E : Type*} {f : Point → E} (hf : TorusPeriodic f) :
    TorusPeriodic (fun z => f z.swap) := by
  exact fun x k => hf x.swap k.swap

theorem TorusPeriodic.derivative {f : Point → ℂ} (hf : TorusPeriodic f) (v : Point) :
    TorusPeriodic (fun z => fderiv ℝ f z v) := by
  intro z k
  have h : (fun x => f (x + (torusPeriod * k.1, torusPeriod * k.2))) = f :=
    funext (fun x => hf x k)
  change fderiv ℝ f (z + (torusPeriod * k.1, torusPeriod * k.2)) v = fderiv ℝ f z v
  rw [← fderiv_comp_add_right (𝕜 := ℝ), h]

theorem Square.fc_derivative {f g : ℝ → ℂ} (hf : Function.Periodic f torusPeriod)
    (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) (n : ℤ) :
    fc g n = Complex.I * (n : ℂ) * fc f n := by
  have hi : IntervalIntegrable g volume 0 torusPeriod := hg.intervalIntegrable (0 : ℝ) torusPeriod
  have ht : f torusPeriod = f 0 := by simpa only [zero_add] using hf 0
  by_cases hn : n = 0
  · subst n
    simp only [fc, neg_zero, wave_zero, one_mul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi, ht,
      sub_self, mul_zero]
  rw [fc_eq_on, fc_eq_on, AddCircle.fourierCoeffOn_of_hasDerivAt torusPeriod_pos hn
    (fun x _ => hd x) hi]
  rw [ht, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hT : (torusPeriod : ℂ) = 2 * (Real.pi : ℂ) := by
    unfold torusPeriod
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hT]
  field_simp [Complex.I_ne_zero]

theorem cCoeff_partial_y {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (hp : TorusPeriodic f) :
    cCoeff (fun z => fderiv ℝ f z (0,1)) = dy (cCoeff f) := by
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (0,1)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have h (x : ℝ) (n : ℤ) :
      fc (fun y => fderiv ℝ f (x,y) (0,1)) n =
        Complex.I * (n : ℂ) * fc (fun y => f (x,y)) n := by
    refine fc_derivative (hp.snd x) (hd.continuous.comp (continuous_const.prodMk continuous_id))
      (fun y => ?_) n
    exact ((hf.differentiable (by simp)) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  funext k
  simp_rw [dy, cCoeff, h, fc_const_mul]

theorem cCoeff_power_bound_y {f : Point → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : TorusPeriodic f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Mode, |(k.2 : ℝ)| ^ m * ‖cCoeff f k‖ ≤ C := by
  induction m generalizing f with
  | zero => simpa only [pow_zero, one_mul] using norm_cCoeff_bounded hf.continuous
  | succ m ih =>
    have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (0,1)) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    obtain ⟨C,hC,hb⟩ := ih hd (hp.derivative (0,1))
    refine ⟨C, hC, fun k => ?_⟩
    simpa only [cCoeff_partial_y hf hp, dy, norm_mul, Complex.norm_I,
      Complex.norm_intCast, one_mul, pow_succ, mul_assoc] using hb k

theorem cCoeff_power_bound_x {f : Point → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : TorusPeriodic f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Mode, |(k.1 : ℝ)| ^ m * ‖cCoeff f k‖ ≤ C := by
  have hs : ContDiff ℝ ∞ (fun z : Point => f z.swap) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨C,hC,hb⟩ := cCoeff_power_bound_y hs hp.swap m
  refine ⟨C,hC,fun k => ?_⟩
  simpa only [cCoeff_swap hf.continuous, Prod.snd_swap] using hb k.swap

theorem cCoeff_weight_bound {f : Point → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : TorusPeriodic f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, weight m k * ‖cCoeff f k‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := cCoeff_power_bound_x hf hp m
  obtain ⟨B,hB,hb⟩ := cCoeff_power_bound_y hf hp m
  obtain ⟨D,hD,hd⟩ := norm_cCoeff_bounded hf.continuous
  refine ⟨4^m * (A+B) + D, by positivity, fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    simpa only [weight, radius_zero, add_zero, one_pow, one_mul] using
      (hd 0).trans (le_add_of_nonneg_left (by positivity : 0 ≤ 4^m * (A+B)))
  have hr : radius k ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    rw [radius, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    linarith only [show 0 ≤ 2 * |(k.1 : ℝ)| * |(k.2 : ℝ)| by positivity]
  apply le_trans _ (le_add_of_nonneg_right hD)
  have hbnd (x : ℝ) (h : 1 + radius k ≤ 4 * x) (h' : |x| ^ m * ‖cCoeff f k‖ ≤ A+B) :
      weight m k * ‖cCoeff f k‖ ≤ 4 ^ m * (A+B) := by
    calc
      _ ≤ (4 * |x|)^m * ‖cCoeff f k‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg k))
          (by linarith only [h, le_abs_self x]) m
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h' (by positivity)
  rcases le_total |(k.1 : ℝ)| |(k.2 : ℝ)| with he | he
  · apply hbnd |(k.2 : ℝ)| (by linarith only [one_le_radius hk, hr, he])
    rw [abs_abs]
    exact (hb k).trans (le_add_of_nonneg_left hA)
  · apply hbnd |(k.1 : ℝ)| (by linarith only [one_le_radius hk, hr, he])
    rw [abs_abs]
    exact (ha k).trans (le_add_of_nonneg_right hB)

theorem cCoeff_rapid {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (hp : TorusPeriodic f) :
    Rapid (cCoeff f) := by
  intro m
  obtain ⟨C,_,hb⟩ := cCoeff_weight_bound hf hp (m+4)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => ?_) (summable_inv_weight.mul_right C)
  apply (le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_weight 4 k))).mpr
  simpa only [weight, add_comm m 4, pow_add, mul_assoc] using hb k

theorem SmoothDatum.toDatum {f : Point → ℝ} (h : SmoothDatum f) : Datum (coeff f) := by
  refine ⟨⟨by rw [coeff_zero, h.mean_zero, Complex.ofReal_zero], coeff_neg f⟩, ?_⟩
  exact cCoeff_rapid (Complex.ofRealCLM.contDiff.comp h.smooth)
    (fun x k => congrArg Complex.ofReal (h.periodic x k))

end DSQG
