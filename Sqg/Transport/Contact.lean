/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Defect
public import Sqg.Transport.Maximum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

/-!
# Hölder and gradient consequences of the increment inequality

At a Hölder contact the affine majorant is the tangent to the power.
At a derivative contact only the directional oscillation at lengths
up to twice the chosen radius is needed.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a : Field} {i : Bool} {x : Point} {h M R β α : ℝ}

private theorem power_tangent (hα : 0 ≤ α) (hα' : α ≤ 1) (hh : 0 < h)
    {z : ℝ} (hz : 0 ≤ z) :
    z^α ≤ h^α * (α * (z/h) + (1-α)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα (sub_nonneg.mpr hα')
    (div_nonneg hz hh.le) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hz hh.le] at h
  exact (div_le_iff₀' (Real.rpow_pos_of_pos hh _)).mp h

/-- Quantitative fractional dissipation at contact with a directional
Hölder modulus, with h the half length of the saturated increment. -/
theorem Rapid.diss_holder_contact (ha : Rapid a) (hb : 0 < β) (hu : β < 2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hM : 0 ≤ M) (hh : 0 < h)
    (hinc : ∀ y z, z ∈ Icc 0 (2*h) → axisDiff i a y z ≤ M * z^α)
    (he : axisDiff i a x h = M * h^α) :
    ((2*h)^2)⁻¹ ^ (β/2) * ((1-α) * M * h^α / 4) ≤
      balNorm (β/2) * axisDiff i (DSQG.diss β a) x h := by
  let m := M * h^α * α / (2*h)
  let c := (1-α) * M * h^α / (2*h)^2
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα') hM) (by positivity)) (by positivity)
  have hcR : c * (2*h)^2 = (1-α) * M * h^α :=
    div_mul_cancel₀ _ (by positivity)
  have hline (z : ℝ) : M * (h^α * (α * (z/h) + (1-α))) = 2*m*z + c*(2*h)^2 := by
    rw [hcR]
    unfold m
    field_simp
  have hlin (y : Point) (z : ℝ) (hz : z ∈ Icc 0 (2*h)) :
      axisDiff i a y z ≤ 2*m*z + c*(2*h)^2 :=
    (hinc y z hz).trans ((mul_le_mul_of_nonneg_left
      (power_tangent hα hα' hh hz.1) hM).trans_eq (hline z))
  have htouch : axisDiff i a x h = 2*m*h + c*(2*h)^2 := by
    rw [← hline, he, div_self hh.ne']
    ring
  have hd := ha.diss_axis_contact hb hu hc (by positivity) ⟨hh.le,by linarith⟩ hlin htouch
  rw [show (1-α) * M * h^α / 4 = c * (2*h-h)^2 by linarith only [hcR]]
  exact hd

theorem partial_neg_field (i : Bool) (a : Field) : partialField i (-a) = -partialField i a := by
  funext k
  cases i <;> simp [partialField, dx, dy]

private theorem Rapid.partial_positive (ha : Rapid a) (hb : 0 < β) (hu : β < 2)
    (hR : 0 < R) (hM : 0 ≤ M) (hinc : ∀ y z, z ∈ Icc 0 R → axisDiff i a y z ≤ 2*M)
    (hm : ∀ y, scalar (DSQG.partialField i a) y ≤ scalar (DSQG.partialField i a) x)
    (hhi : 4*M ≤ R * scalar (DSQG.partialField i a) x) :
    (R^2)⁻¹ ^ (β/2) * scalar (DSQG.partialField i a) x ≤
      2 * balNorm (β/2) * scalar (DSQG.diss β (DSQG.partialField i a)) x := by
  let c := 2*M/R^2
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * R^2 = 2*M := div_mul_cancel₀ _ (by positivity)
  have hd := ha.diss_partial_max (m := 0) hb hu hc hR (fun y z hz => by
    simpa only [mul_zero,zero_mul,zero_add,he] using hinc y z hz) hm
  have hhalf : 2 * (0 + c*R) ≤ scalar (DSQG.partialField i a) x := by
    apply (mul_le_mul_iff_right₀ hR).mp
    linarith only [he,hhi]
  linarith only [hd, mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (R^2)⁻¹ ^ (β/2) by positivity)]

/-- A component of the gradient at its maximum absolute value dissipates
at rate at least R^(-β)/(2 balNorm (β/2)) if its size is at least
twice the directional oscillation divided by R. -/
theorem Rapid.diss_partial_product (ha : Rapid a) (hb : 0 < β) (hu : β < 2)
    (hR : 0 < R) (hM : 0 ≤ M) (hinc : ∀ y z, z ∈ Icc 0 R → |axisDiff i a y z| ≤ 2*M)
    (hm : ∀ y, |scalar (DSQG.partialField i a) y| ≤ |scalar (DSQG.partialField i a) x|)
    (hhi : 4*M ≤ R * |scalar (DSQG.partialField i a) x|) :
    (R^2)⁻¹ ^ (β/2) * (scalar (DSQG.partialField i a) x)^2 ≤
      2 * balNorm (β/2) * scalar (DSQG.partialField i a) x *
        scalar (DSQG.diss β (DSQG.partialField i a)) x := by
  rcases le_total 0 (scalar (DSQG.partialField i a) x) with h | h
  · rw [abs_of_nonneg h] at hhi
    have hd := ha.partial_positive hb hu hR hM
      (fun y z hz => (le_abs_self _).trans (hinc y z hz))
      (fun y => (le_abs_self _).trans ((hm y).trans_eq (abs_of_nonneg h))) hhi
    linarith only [mul_le_mul_of_nonneg_left hd h]
  · have hd := ha.neg_field.partial_positive (i := i) (x := x) hb hu hR hM
      (fun y z hz => by
        have he : axisDiff i (-a) y z = -axisDiff i a y z := by
          rw [axisDiff,axisDiff,scalar_neg,scalar_neg]; ring
        rw [he]
        exact (neg_le_abs _).trans (hinc y z hz))
      (fun y => by
        rw [partial_neg_field, scalar_neg, scalar_neg]
        exact (neg_le_abs _).trans ((hm y).trans_eq (abs_of_nonpos h)))
      (by rw [partial_neg_field, scalar_neg, ← abs_of_nonpos h]; exact hhi)
    rw [partial_neg_field, scalar_neg, diss_neg, scalar_neg] at hd
    linarith only [mul_le_mul_of_nonneg_left hd (neg_nonneg.mpr h)]

end DSQG
