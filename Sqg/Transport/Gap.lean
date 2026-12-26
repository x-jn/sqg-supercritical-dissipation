/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Fractional
public import Sqg.Fourier.Inversion
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative damping at an absolute maximum

The difference of two resolvents gains four powers of the frequency. This
allows a uniform bound using only a bound on the individual coefficients.
The zero coefficient must vanish in this step.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set MeasureTheory

variable {a : Field} {M t β : ℝ}

def resConstant : ℝ := 16 * ∑' k : Mode, (weight 4 k)⁻¹

theorem resConstant_nonneg : 0 ≤ resConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun k => inv_nonneg.mpr (weight_nonneg _ k))

def resCutoff : ℝ := (4 * (1 + resConstant))⁻¹

theorem resCutoff_pos : 0 < resCutoff := by
  unfold resCutoff
  have := resConstant_nonneg
  positivity

private theorem cutoff_bounds (ht : 0 < t) (hl : t ≤ resCutoff) :
    t ≤ 1 ∧ t ^ 2 * resConstant ≤ 1/4 := by
  have hc := resConstant_nonneg
  rw [resCutoff, ← one_div] at hl
  have ht' := (le_div_iff₀ (show 0 < 4 * (1 + resConstant) by positivity)).mp hl
  have hn := mul_nonneg ht.le hc
  have h1 : t ≤ 1 := by linarith
  exact ⟨h1, by linarith [mul_le_mul_of_nonneg_right h1 hn]⟩

private theorem ellRes_difference_bound (ht : 0 < t) (k : Mode) (hk : k ≠ 0) :
    |(t + radius k ^ 2)⁻¹ - (2*t + radius k ^ 2)⁻¹| ≤
      t * (16 * (weight 4 k)⁻¹) := by
  have hr := one_le_radius hk
  have hr' : 0 < radius k := zero_lt_one.trans_le hr
  have hw : weight 4 k ≤ 16 * ((t + radius k ^ 2) * (2*t + radius k ^ 2)) := by
    calc
      _ ≤ (2 * radius k)^4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 16 * ((radius k)^2 * (radius k)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (le_add_of_nonneg_left ht.le) (le_add_of_nonneg_left (by positivity))
          (sq_nonneg _) (by positivity)) (by positivity)
  have hw' : 0 < weight 4 k := zero_lt_one.trans_le (one_le_weight _ _)
  have he : (t + radius k ^ 2)⁻¹ - (2*t + radius k ^ 2)⁻¹ =
      t / ((t + radius k ^ 2) * (2*t + radius k ^ 2)) := by
    field_simp
    ring
  rw [he, abs_of_pos (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by
    rw [← one_div, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) hw').mpr (by simpa using hw)) ht.le

theorem Rapid.ellRes_difference_le (ha : Rapid a) (h₀ : a 0 = 0)
    (hM : ∀ k, ‖a k‖ ≤ M) (ht : 0 < t) (x : Point) :
    scalar (DSQG.ellRes t a) x - scalar (DSQG.ellRes (2*t) a) x ≤ t * M * resConstant := by
  have h := ((ha.ellRes ht).hasSum_synth x).sub
    ((ha.ellRes (show 0 < 2*t by positivity)).hasSum_synth x)
  have hMn := (norm_nonneg _).trans (hM 0)
  have hsum := (summable_inv_weight.hasSum.mul_left 16).mul_left (t * M)
  rw [scalar, scalar, ← Complex.sub_re]
  refine (Complex.re_le_norm _).trans (h.norm_le_of_bounded hsum fun k => ?_)
  by_cases hk : k = 0
  · simp only [hk, DSQG.ellRes, h₀, mul_zero, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (mul_nonneg ht.le hMn)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (weight_nonneg _ _)))
  rw [DSQG.ellRes, DSQG.ellRes, ← sub_mul, ← sub_mul, ← Complex.ofReal_sub,
    norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ t * (16 * (weight 4 k)⁻¹) * M :=
      mul_le_mul (ellRes_difference_bound ht k hk) (hM k) (norm_nonneg _)
        (mul_nonneg ht.le (mul_nonneg (by norm_num) (inv_nonneg.mpr (weight_nonneg _ _))))
    _ = _ := by ring

private theorem balValue_lower (ha : Rapid a) (h₀ : a 0 = 0) {x : Point}
    (hm : ∀ y, scalar a y ≤ scalar a x) (hM : ∀ k, ‖a k‖ ≤ scalar a x)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc 0 resCutoff) :
    scalar a x / 4 ≤ balValue p a x t := by
  have htn : 0 < t := ht.1
  obtain ⟨ht1, ht2⟩ := cutoff_bounds htn ht.2
  have hm0 := (norm_nonneg _).trans (hM 0)
  have h1 := ha.resolvent_at_max (show 0 < 2*t by positivity) hm
  have h2 := mul_le_mul_of_nonneg_left (ha.ellRes_difference_le h₀ hM htn x) htn.le
  have h3 := mul_le_mul_of_nonneg_right ht2 hm0
  have h4 : scalar a x / 4 ≤ scalar a x - t * scalar (ellRes t a) x := by
    linarith only [h1, h2, h3]
  have he : t ≤ t ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htn ht1 hp.2.le
  have hn : 0 ≤ t⁻¹ * scalar a x - scalar (ellRes t a) x :=
    sub_nonneg.mpr ((le_inv_mul_iff₀ htn).mpr (ha.resolvent_at_max htn hm))
  unfold balValue
  apply le_trans _ (mul_le_mul_of_nonneg_right he hn)
  rwa [mul_sub, mul_inv_cancel_left₀ htn.ne']

/-- A universal positive constant for mean-zero damping on the square torus. -/
def torusDamping (β : ℝ) : ℝ := resCutoff / (4 * balNorm (β/2))

theorem torusDamping_pos (hb : 0 < β) (hu : β < 2) : 0 < torusDamping β :=
  div_pos resCutoff_pos (mul_pos (by norm_num) (balNorm_pos ⟨by linarith, by linarith⟩))

theorem Rapid.diss_lower_of_coeff (ha : Rapid a) (h₀ : a 0 = 0)
    (hb : 0 < β) (hu : β < 2) {x : Point}
    (hm : ∀ y, scalar a y ≤ scalar a x) (hM : ∀ k, ‖a k‖ ≤ scalar a x) :
    torusDamping β * scalar a x ≤ scalar (DSQG.diss β a) x := by
  have hp : β/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hi, he⟩ := ha.balRepresentation hp x
  rw [mul_div_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)] at he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] balValue (β/2) a x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg
      (Real.rpow_nonneg (le_of_lt ht) _) (sub_nonneg.mpr
        ((le_inv_mul_iff₀ ht).mpr (ha.resolvent_at_max ht hm)))
  have h1 := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun t ht => balValue_lower ha h₀ hm hM hp ht) (hi.mono_set Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le resCutoff_pos.le, sub_zero] at h1
  have h2 := h1.trans (setIntegral_mono_set hi hn (Filter.Eventually.of_forall Ioc_subset_Ioi_self))
  rw [he] at h2
  rw [torusDamping, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) (balNorm_pos hp))]
  linarith only [h2]

theorem Datum.norm_coeff_le_scalar_bound (ha : Datum a)
    (hm : ∀ y, |scalar a y| ≤ M) (k : Mode) : ‖a k‖ ≤ M := by
  rw [← ha.coeff_scalar, coeff, cCoeff]
  refine Square.norm_fc_le (fun x _ => Square.norm_fc_le (fun y _ => ?_) _) _
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hm (x,y)

/-- At a positive extremum that dominates the absolute value, the dissipation
is bounded below by a uniform positive multiple of the extremum. -/
theorem Datum.diss_at_abs_max (ha : Datum a) (hb : 0 < β) (hu : β < 2) {x : Point}
    (hm : ∀ y, |scalar a y| ≤ scalar a x) :
    torusDamping β * scalar a x ≤ scalar (DSQG.diss β a) x :=
  ha.2.diss_lower_of_coeff ha.1.1 hb hu (fun z => (le_abs_self _).trans (hm z))
    (ha.norm_coeff_le_scalar_bound hm)

end DSQG
