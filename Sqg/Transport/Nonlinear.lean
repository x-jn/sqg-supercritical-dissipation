/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Maximum
public import Sqg.Transport.Lattice
import Mathlib.Tactic.FieldSimp

/-!
# Nonlinear pointwise dissipation from the mean square

The resolvent scale can be chosen in terms of the ratio of the maximum
to the root mean square. This yields an amplitude-dependent dissipation
bound and the sharp smoothing exponent in dimension two.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Filter Topology Set MeasureTheory

variable {a : Field} {β t T : ℝ}

private theorem ellRes_term (h₀ : a 0 = 0) (ht : 0 < t) (x : Point) (k : Mode) :
    |t * (ellRes t a k * phase k x).re| ≤ resSymbol t k * ‖a k‖ := by
  by_cases hk : k = 0
  · simp [hk, h₀, ellRes]
  rw [abs_mul, abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) ht.le).trans
  rw [ellRes, norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), resSymbol, ite_eq_right hk, div_eq_mul_inv, mul_assoc]

/-- The normalized resolvent maps the mean-zero L² space to L∞. -/
theorem Rapid.ellRes_sq (ha : Rapid a) (h₀ : a 0 = 0) (ht : 0 < t) (x : Point) :
    (t * scalar (DSQG.ellRes t a) x)^2 ≤ 256 * t * mass a := by
  have hmass : Summable (fun k => ‖a k‖^2) := by
    simpa only [one_mul] using ha.energy_series (m := 0) (w := fun _ => 1)
      (fun k => by simp [weight])
  have hm : mass a = ∑' k, ‖a k‖^2 := by simp only [mass, energy, one_mul]
  obtain ⟨hs,hb⟩ := resSymbol_sq_sum ht
  have h : Tendsto (fun s : Finset Mode => ∑ k ∈ s,
      t * (DSQG.ellRes t a k * phase k x).re) atTop (𝓝 (t * scalar (DSQG.ellRes t a) x)) :=
    ((ha.ellRes ht).hasSum_scalar x).mul_left t
  apply le_of_tendsto (h.pow 2)
  refine Eventually.of_forall fun s => ?_
  have hab := (Finset.abs_sum_le_sum_abs _ s).trans
    (Finset.sum_le_sum fun k (_ : k ∈ s) => ellRes_term h₀ ht x k)
  refine (sq_le_sq.mpr (hab.trans (le_abs_self _))).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq s (resSymbol t) (fun k => ‖a k‖)).trans ?_)
  rw [hm]
  exact mul_le_mul ((hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hb)
    (hmass.sum_le_tsum s (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem balValue_lower_of_mass (ha : Datum a) {x : Point} (hm : 0 ≤ scalar a x)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc 0 T)
    (hM : 1024 * T * mass a ≤ (scalar a x)^2) :
    T^(p-1) * (scalar a x / 2) ≤ balValue p a x t := by
  have htn : 0 < t := ht.1
  have hmass : 0 ≤ mass a := tsum_nonneg (fun _ => mul_nonneg zero_le_one (sq_nonneg _))
  have hsq := ha.2.ellRes_sq ha.1.1 htn x
  have h1 : t * scalar (ellRes t a) x ≤ scalar a x / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [hsq, hM, mul_le_mul_of_nonneg_right ht.2 hmass]
  have h2 : scalar a x / 2 ≤ scalar a x - t * scalar (ellRes t a) x := by linarith
  calc
    _ ≤ t^(p-1) * (scalar a x - t * scalar (ellRes t a) x) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos htn ht.2 (sub_nonpos.mpr hp.2.le)) h2
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one htn.ne', balValue]
      field_simp

/-- The scale T is arbitrary as long as 1024 T times the mean square
is bounded by the square of the positive spatial maximum. -/
theorem Datum.diss_at_max_of_mass (ha : Datum a) (hb : 0 < β) (hu : β < 2)
    {x : Point} (hm : ∀ y, scalar a y ≤ scalar a x) (hx : 0 ≤ scalar a x)
    (hT : 0 < T) (hM : 1024 * T * mass a ≤ (scalar a x)^2) :
    T^(β/2) * scalar a x ≤ 2 * balNorm (β/2) * scalar (DSQG.diss β a) x := by
  have hp : β / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hi, he⟩ := ha.2.balRepresentation hp x
  rw [mul_div_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)] at he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] balValue (β/2) a x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg
      (Real.rpow_nonneg (le_of_lt ht) _) (sub_nonneg.mpr
        ((le_inv_mul_iff₀ ht).mpr (ha.2.resolvent_at_max ht hm)))
  have h1 := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun t ht => balValue_lower_of_mass ha hx hp ht hM) (hi.mono_set Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le hT.le, sub_zero, Real.rpow_sub_one hT.ne'] at h1
  have h2 := h1.trans (setIntegral_mono_set hi hn (Eventually.of_forall Ioc_subset_Ioi_self))
  rw [he] at h2
  field_simp at h2
  linarith only [h2]

/-- Dissipation on either sign of a point realizing the maximum absolute value. -/
theorem Datum.diss_product_of_mass (ha : Datum a) (hb : 0 < β) (hu : β < 2)
    {x : Point} (hm : ∀ y, |scalar a y| ≤ |scalar a x|) (hT : 0 < T)
    (hM : 1024 * T * mass a ≤ (scalar a x)^2) :
    T^(β/2) * (scalar a x)^2 ≤
      2 * balNorm (β/2) * scalar a x * scalar (DSQG.diss β a) x := by
  rcases le_total 0 (scalar a x) with h | h
  · have hpos := ha.diss_at_max_of_mass hb hu
      (fun y => (le_abs_self _).trans ((hm y).trans_eq (abs_of_nonneg h))) h hT hM
    linarith only [mul_le_mul_of_nonneg_left hpos h]
  · have hneg := ha.neg_field.diss_at_max_of_mass hb hu (x := x) (fun y => by
      rw [scalar_neg, scalar_neg]; exact (neg_le_abs _).trans ((hm y).trans_eq (abs_of_nonpos h)))
      (by rw [scalar_neg]; exact neg_nonneg.mpr h) hT
      (by simpa only [mass, energy, Pi.neg_apply, norm_neg, scalar_neg, neg_sq] using hM)
    rw [scalar_neg, diss_neg, scalar_neg] at hneg
    linarith only [mul_le_mul_of_nonneg_left hneg (neg_nonneg.mpr h)]

end DSQG
