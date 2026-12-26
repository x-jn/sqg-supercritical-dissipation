/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Oscillation
public import Sqg.Transport.Fractional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Dissipation at contact with an affine modulus

The resolvent defect is nonnegative at a maximum over translations. On a
fixed interval of parameters the parabola gives a quantitative lower bound.
The resulting inequalities use only increments of the original field of
half length at most R.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter MeasureTheory

variable {a : Field} {i : Bool} {x : Point} {h t m c R β : ℝ}

private theorem integrated_defect {p B T I : ℝ} {F : ℝ → ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hT : 0 < T)
    (hi : IntegrableOn F (Ioi 0)) (he : (∫ t in Ioi 0, F t) = balNorm p * I)
    (hn : ∀ t : ℝ, 0 < t → 0 ≤ F t) (hb : ∀ t ∈ Ioc 0 T, t^(p-1)*B ≤ F t) :
    T^p * B ≤ balNorm p * I := by
  rw [← he]
  rcases le_total B 0 with hB | hB
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hB).trans
      (setIntegral_nonneg measurableSet_Ioi hn)
  have hne : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := ae_restrict_of_forall_mem measurableSet_Ioi hn
  have h1 (t : ℝ) (ht : t ∈ Ioc 0 T) : T^(p-1)*B ≤ F t :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (sub_nonpos.mpr hp.2.le)) hB).trans (hb t ht)
  have h2 := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
    h1 (hi.mono_set Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le hT.le, sub_zero, Real.rpow_sub_one hT.ne'] at h2
  apply le_trans _ (h2.trans (setIntegral_mono_set hi hne (Eventually.of_forall Ioc_subset_Ioi_self)))
  exact le_of_eq (by field_simp)

private theorem balValue_defect (a : Field) (p : ℝ) (x : Point) (ht : 0 < t) :
    balValue p a x t = t^(p-1)*(scalar a x - t*scalar (ellRes t a) x) := by
  rw [balValue, Real.rpow_sub_one ht.ne']
  field_simp

/-- The derivative estimate depends on an upper bound for positive increments
in just one coordinate. -/
theorem Rapid.diss_partial_max (ha : Rapid a) (hb : 0 < β) (hu : β < 2)
    (hc : 0 ≤ c) (hR : 0 < R)
    (hinc : ∀ y z, z ∈ Icc 0 R → axisDiff i a y z ≤ 2*m*z + c*R^2)
    (hm : ∀ y, scalar (DSQG.partialField i a) y ≤ scalar (DSQG.partialField i a) x) :
    (R^2)⁻¹ ^ (β/2) * (scalar (DSQG.partialField i a) x - (m + c*R)) ≤
      balNorm (β/2) * scalar (DSQG.diss β (DSQG.partialField i a)) x := by
  have hp : β/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd := ha.partialField i
  obtain ⟨hi,he⟩ := hd.balRepresentation hp x
  rw [mul_div_cancel₀ β (by norm_num : (2:ℝ) ≠ 0)] at he
  refine integrated_defect hp (by positivity) hi he ?_ ?_
  · intro t ht
    rw [balValue_defect _ _ _ ht]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hd.resolvent_at_max ht hm))
  · intro t ht
    have ht0 : 0 < t := ht.1
    have hs : t * R^2 ≤ 1 := (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using ht.2)
    rw [balValue_defect _ _ _ ht0]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (ha.resolvent_partial ht0 hc hR hs hinc x) _) (by positivity)

private theorem Rapid.resolvent_diff_max (ha : Rapid a) (ht : 0 < t)
    (hm : ∀ y, axisDiff i a y h ≤ axisDiff i a x h) :
    t * axisDiff i (DSQG.ellRes t a) x h ≤ axisDiff i a x h := by
  have hb := ha.ellRes ht
  have hc : Continuous (fun y => axisDiff i (DSQG.ellRes t a) y h) := by
    have hsc := hb.differentiable_scalar.continuous
    unfold axisDiff axisShift
    fun_prop
  obtain ⟨y, _, hy⟩ := periodSquare_compact.exists_isMaxOn periodSquare_nonempty hc.continuousOn
  have hmax (z : Point) : axisDiff i (DSQG.ellRes t a) z h ≤
      axisDiff i (DSQG.ellRes t a) y h := by
    obtain ⟨w, hw, hwz⟩ := hb.axis_in_square i z h
    rw [← hwz]
    exact isMaxOn_iff.mp hy w hw
  have ev := ha.axis_resolvent ht i y h
  linarith only [ev, hb.axis_curvature i hmax, hb.axis_curvature (!i) hmax,
    mul_le_mul_of_nonneg_left (hmax x) ht.le, hm y]

/-- Quantitative fractional dissipation at an increment saturating an
affine modulus. There is no assumption on larger increments. -/
theorem Rapid.diss_axis_contact (ha : Rapid a) (hb : 0 < β) (hu : β < 2)
    (hc : 0 ≤ c) (hR : 0 < R) (hh : h ∈ Icc 0 R)
    (hinc : ∀ y z, z ∈ Icc 0 R → axisDiff i a y z ≤ 2*m*z + c*R^2)
    (he : axisDiff i a x h = 2*m*h + c*R^2) :
    (R^2)⁻¹ ^ (β/2) * (c * (R-h)^2) ≤ balNorm (β/2) * axisDiff i (DSQG.diss β a) x h := by
  have hp : β/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨ip,ep⟩ := ha.balRepresentation hp (axisShift i x h)
  obtain ⟨in',en⟩ := ha.balRepresentation hp (axisShift i x (-h))
  let F := fun t => balValue (β/2) a (axisShift i x h) t - balValue (β/2) a (axisShift i x (-h)) t
  have hF (t : ℝ) (ht : 0 < t) :
      F t = t^(β/2-1) * (axisDiff i a x h - t * axisDiff i (DSQG.ellRes t a) x h) := by
    simp only [F, axisDiff, balValue_defect _ _ _ ht]
    ring
  have hI : (∫ t in Ioi 0, F t) = balNorm (β/2) * axisDiff i (DSQG.diss β a) x h := by
    unfold F
    rw [integral_sub ip in', ep, en, mul_div_cancel₀ β (by norm_num : (2:ℝ) ≠ 0),
      axisDiff, mul_sub]
  refine integrated_defect (F := F) hp (by positivity) (ip.sub in') hI ?_ ?_
  · intro t ht
    rw [hF t ht]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (ha.resolvent_diff_max ht (fun y => (hinc y h hh).trans_eq he.symm)))
  · intro t ht
    have ht0 : 0 < t := ht.1
    have hs : t * R^2 ≤ 1 := (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using ht.2)
    rw [hF t ht0, he]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [ha.resolvent_increment ht0 hc hR hs hinc x hh]) (by positivity)

end DSQG
