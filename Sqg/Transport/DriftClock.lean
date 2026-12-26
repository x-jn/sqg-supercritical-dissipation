/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Smoothing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The effective diffusion time under a variable strain

Integrating the full history of an upper bound on the velocity gradient
determines an admissible length for the gradient barrier.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set MeasureTheory

variable {K : ℝ → ℝ} {β ν s t : ℝ}

/-- Time weighted by compression between each intermediate time and the
target time. No extension past the target time appears in the value. -/
def strainTime (β : ℝ) (K : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ r in s..t, Real.exp (-β * (∫ u in r..t, K u))

private def strainFactor (β : ℝ) (K : ℝ → ℝ) (s r : ℝ) : ℝ :=
  Real.exp (β * (∫ u in s..r, K u))

private theorem strain_factorization (hK : Continuous K) (β s : ℝ) :
    strainTime β K s = fun t =>
      strainFactor (-β) K s t * ∫ r in s..t, strainFactor β K s r := by
  funext t
  rw [strainTime, ← intervalIntegral.integral_const_mul (strainFactor (-β) K s t)]
  congr 1
  funext r
  rw [strainFactor, strainFactor, ← Real.exp_add]
  congr 1
  linarith only [congrArg (β * ·) (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hK.intervalIntegrable s r) (hK.intervalIntegrable r t))]

private theorem strainFactor_deriv (hK : Continuous K) (β s r : ℝ) :
    HasDerivAt (strainFactor β K s) (strainFactor β K s r * (β * K r)) r := by
  have h := intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable s r)
    hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt
  exact (h.const_mul β).exp

private theorem strainFactor_cont (hK : Continuous K) (β s : ℝ) :
    Continuous (strainFactor β K s) :=
  continuous_iff_continuousAt.mpr fun r => (strainFactor_deriv hK β s r).continuousAt

theorem strainTime_pos (hK : Continuous K) (β : ℝ) (hst : s < t) :
    0 < strainTime β K s t := by
  rw [strain_factorization hK]
  refine mul_pos (Real.exp_pos _) ?_
  exact intervalIntegral.integral_pos hst (strainFactor_cont hK β s).continuousOn
    (fun _ _ => (Real.exp_pos _).le) ⟨s,left_mem_Icc.mpr hst.le,Real.exp_pos _⟩

theorem strainTime_deriv (hK : Continuous K) (β s t : ℝ) :
    HasDerivAt (strainTime β K s) (1 - β * K t * strainTime β K s t) t := by
  have h := strainFactor_cont hK β s
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable s t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have he : strainFactor (-β) K s t * strainFactor β K s t = 1 := by
    simp only [strainFactor, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rw [strain_factorization hK]
  convert (strainFactor_deriv hK (-β) s t).fun_mul hd using 1
  linarith only [he]

/-- A coarser lower bound retaining only the total accumulated strain. -/
theorem strainTime_lower (hK : Continuous K) (hb : 0 < β) (hst : s ≤ t)
    (hn : ∀ u ∈ Icc s t, 0 ≤ K u) :
    (t-s) * Real.exp (-β * (∫ u in s..t, K u)) ≤ strainTime β K s t := by
  have hc := strainFactor_cont hK β s
  have hmono : t-s ≤ ∫ r in s..t, strainFactor β K s r := by
    have hh : ∀ r ∈ Icc s t, 1 ≤ strainFactor β K s r := by
      intro r hr
      exact Real.one_le_exp_iff.mpr (mul_nonneg hb.le (intervalIntegral.integral_nonneg hr.1
        (fun u hu => hn u ⟨hu.1,hu.2.trans hr.2⟩)))
    have hi := intervalIntegral.integral_mono_on (μ := volume) hst
      (continuous_const.intervalIntegrable s t) (hc.intervalIntegrable s t) hh
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hi
  rw [strain_factorization hK, mul_comm]
  exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le

/-- A length scale computable from the strain history and the viscosity. -/
def strainScale (β ν : ℝ) (K : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (smoothingRate β ν * strainTime β K s t) ^ (β⁻¹)

theorem strainScale_zero (hb : 0 < β) (ν : ℝ) (K : ℝ → ℝ) (s : ℝ) :
    strainScale β ν K s s = 0 := by
  simp only [strainScale, strainTime, intervalIntegral.integral_same, mul_zero,
    Real.zero_rpow (inv_ne_zero hb.ne')]

theorem strainScale_continuous (hK : Continuous K) (hb : 0 < β) (ν s : ℝ) :
    Continuous (strainScale β ν K s) := by
  have hc : Continuous (strainTime β K s) := continuous_iff_continuousAt.mpr
    (fun t => (strainTime_deriv hK β s t).continuousAt)
  exact (continuous_const.mul hc).rpow_const (fun _ => Or.inr (inv_nonneg.mpr hb.le))

theorem strainScale_pos (hK : Continuous K) (hb : 0 < β) (hu : β < 2) (hn : 0 < ν)
    (hst : s < t) : 0 < strainScale β ν K s t :=
  Real.rpow_pos_of_pos (mul_pos (smoothingRate_pos hb hu hn) (strainTime_pos hK β hst)) _

private theorem scale_power {z : ℝ} (hb : 0 < β) (hz : 0 < z) :
    ((z ^ β⁻¹)^2)⁻¹ ^ (β/2) = z⁻¹ := by
  rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat,
    mul_div_cancel₀ β (by norm_num : (2:ℝ) ≠ 0), Real.rpow_inv_rpow hz.le hb.ne']

theorem strainScale_barrier (hK : Continuous K) (hb : 0 < β) (hu : β < 2) (hn : 0 < ν)
    (hst : s < t) :
    ∃ d : ℝ, HasDerivAt (strainScale β ν K s) d t ∧
      2 * balNorm (β/2) * (d + K t * strainScale β ν K s t) =
        ν * strainScale β ν K s t * (strainScale β ν K s t ^ 2)⁻¹ ^ (β/2) := by
  have hB : 0 < balNorm (β/2) := balNorm_pos ⟨by linarith, by linarith⟩
  have hr := smoothingRate_pos hb hu hn
  have ht := strainTime_pos hK β hst
  have hz := mul_pos hr ht
  have hd := ((strainTime_deriv hK β s t).const_mul (smoothingRate β ν)).rpow_const
    (p := β⁻¹) (Or.inl hz.ne')
  refine ⟨_,hd,?_⟩
  rw [strainScale, scale_power hb hz, Real.rpow_sub_one hz.ne']
  have he : 2*balNorm (β/2)*smoothingRate β ν = ν*β := by
    unfold smoothingRate
    field_simp
  field_simp
  linarith only [he]

end DSQG
