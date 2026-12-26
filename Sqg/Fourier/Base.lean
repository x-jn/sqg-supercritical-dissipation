/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Physical
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Normalized coefficients of periodic lifts

The square is [0, 2π]². The coefficients have negative phase and a factor
1/(2π) for each coordinate. The integral formulas below make this convention
independent of the choice of Haar measure on the circle in Mathlib.
-/

@[expose] public section
noncomputable section

namespace DSQG

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

abbrev torusPeriod : ℝ := 2 * Real.pi

theorem torusPeriod_pos : 0 < torusPeriod := mul_pos zero_lt_two Real.pi_pos

def TorusPeriodic {E : Type*} (f : Point → E) : Prop :=
  ∀ x : Point, ∀ k : Mode,
    f (x + (torusPeriod * k.1, torusPeriod * k.2)) = f x

/-- Average with respect to probability area measure on the period cell. -/
def cellMean (f : Point → ℝ) : ℝ :=
  (torusPeriod ^ 2)⁻¹ * ∫ x in (0 : ℝ)..torusPeriod, ∫ y in (0 : ℝ)..torusPeriod, f (x,y)

/-- Purely physical conditions on the datum. -/
structure SmoothDatum (f : Point → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : TorusPeriodic f
  mean_zero : cellMean f = 0

namespace Square

def wave (n : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * (n : ℂ) * x)

def fc (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (torusPeriod : ℂ)⁻¹ * ∫ x in (0 : ℝ)..torusPeriod, wave (-n) x * f x

theorem wave_eq (n : ℤ) (x : ℝ) :
    wave n x = AddCircle.fourier n (x : AddCircle torusPeriod) := by
  rw [wave, AddCircle.fourier_coe_apply]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold torusPeriod
  push_cast
  field_simp

theorem wave_norm (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  rw [wave_eq, AddCircle.fourier_apply]
  exact Circle.norm_coe _

theorem wave_neg (n : ℤ) (x : ℝ) : wave (-n) x = conj (wave n x) := by
  rw [wave_eq, wave_eq, AddCircle.fourier_neg]

theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

theorem phase_eq (k : Mode) (x : Point) :
    phase k x = wave k.1 x.1 * wave k.2 x.2 := by
  unfold phase wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fc_eq_on (f : ℝ → ℂ) (n : ℤ) :
    fc f n = AddCircle.fourierCoeffOn torusPeriod_pos f n := by
  rw [fc, AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  simp only [wave_eq, smul_eq_mul, Complex.real_smul, one_div, Complex.ofReal_inv]

theorem fc_const_mul (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    fc (fun x => c * f x) n = c * fc f n := by
  rw [fc_eq_on, fc_eq_on, AddCircle.fourierCoeffOn_const_mul]

theorem fc_neg (f : ℝ → ℂ) (n : ℤ) :
    fc (fun x => conj (f x)) (-n) = conj (fc f n) := by
  simp only [fc, intervalIntegral.integral_of_le torusPeriod_pos.le, map_mul, map_inv₀,
    Complex.conj_ofReal, ← integral_conj, ← wave_neg]

theorem norm_fc_le {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) torusPeriod, ‖f x‖ ≤ C) (n : ℤ) :
    ‖fc f n‖ ≤ C := by
  rw [fc, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos torusPeriod_pos]
  apply (inv_mul_le_iff₀ torusPeriod_pos).2
  have e : torusPeriod * C = C * |torusPeriod - 0| := by
    rw [sub_zero, abs_of_pos torusPeriod_pos, mul_comm]
  rw [e]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [norm_mul, wave_norm, one_mul]
  exact h x (by simpa only [uIcc_of_le torusPeriod_pos.le] using uIoc_subset_uIcc hx)

end Square

open Square

def cCoeff (f : Point → ℂ) (k : Mode) : ℂ :=
  fc (fun x => fc (fun y => f (x,y)) k.2) k.1

def coeff (f : Point → ℝ) : Field := cCoeff (fun z => (f z : ℂ))

theorem cCoeff_formula (f : Point → ℂ) (k : Mode) :
    cCoeff f k = ((torusPeriod : ℂ)^2)⁻¹ *
      ∫ x in (0 : ℝ)..torusPeriod, ∫ y in (0 : ℝ)..torusPeriod,
        phase (-k) (x,y) * f (x,y) := by
  simp only [cCoeff, fc, phase_eq, Prod.fst_neg, Prod.snd_neg, mul_assoc,
    intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm (wave _ _) (torusPeriod : ℂ)⁻¹,
    intervalIntegral.integral_const_mul, pow_two, mul_inv, mul_assoc]

theorem coeff_zero (f : Point → ℝ) : coeff f 0 = (cellMean f : ℂ) := by
  rw [coeff, cCoeff_formula]
  simp only [neg_zero, phase_eq, Prod.fst_zero, Prod.snd_zero, wave_zero, one_mul,
    cellMean, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    intervalIntegral.integral_ofReal]

theorem coeff_neg (f : Point → ℝ) (k : Mode) : coeff f (-k) = star (coeff f k) := by
  simp only [coeff, cCoeff, Prod.fst_neg, Prod.snd_neg, Complex.star_def]
  rw [← fc_neg]
  simp_rw [← fc_neg, Complex.conj_ofReal]

theorem norm_cCoeff_bounded {f : Point → ℂ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖cCoeff f k‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) torusPeriod ×ˢ Icc (0 : ℝ) torusPeriod) hf.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun k => norm_fc_le (fun x hx => ?_) _⟩
  exact norm_fc_le (fun y hy => (hC (x,y) ⟨hx,hy⟩).trans (le_max_right 0 C)) _

theorem cCoeff_swap {f : Point → ℂ} (hf : Continuous f) (k : Mode) :
    cCoeff (fun z => f z.swap) k.swap = cCoeff f k := by
  rw [cCoeff_formula, cCoeff_formula]
  congr 1
  rw [intervalIntegral_intervalIntegral_swap (F := fun x y =>
    phase (-k) (x,y) * f (x,y))]
  · simp only [phase_eq, Prod.fst_neg, Prod.snd_neg, Prod.fst_swap, Prod.snd_swap,
      Prod.swap_prod_mk, mul_comm (wave (-k.2) _)]
  · have hc : Continuous (Function.uncurry (fun x y =>
        phase (-k) (x,y) * f (x,y))) := by
      change Continuous (fun z : Point => phase (-k) z * f z)
      exact (by unfold phase; fun_prop : Continuous (phase (-k))).mul hf
    apply (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc

end DSQG
