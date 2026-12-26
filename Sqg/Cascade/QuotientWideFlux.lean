/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideGeometry

/-! # Summing the fifth-order triad estimate

Adapted from Sqg.Cascade.Flux. -/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open FluxData

private lemma properties {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ}
    (hw : W = w5 N ∨ W = v5 N) :
    (∀ k, W (-k) = W k) ∧ (∀ k, 0 ≤ W k) ∧ (∀ k, |W k| ≤ weight 5 k) := by
  rcases hw with rfl | rfl
  · exact ⟨fun k => by simp [w5], w5_nonneg (zero_le_one.trans hN), w5_bound hN⟩
  · exact ⟨fun k => by simp [v5,w5], v5_nonneg (zero_le_one.trans hN), v5_bound hN⟩

private lemma low_norm_nonneg (N : ℝ) (a : Field) (k : Mode) : 0 ≤ low N k * ‖a k‖ := by
  apply mul_nonneg _ (norm_nonneg _)
  unfold low
  split
  · exact radius_nonneg _
  · exact le_rfl

lemma wide_low_series {a : Field} (ha : Rapid a) (N : ℝ) :
    Summable (fun k => low N k * ‖a k‖) := by
  refine Summable.of_nonneg_of_le (low_norm_nonneg N a) ?_ ha.summable_radius
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold low
  split
  · exact le_rfl
  · exact radius_nonneg _

private lemma abs_sum_le {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (h : ∀ i, |f i| ≤ g i) : |x| ≤ y :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

/-- A bound that retains the numerical constant of the pointwise estimate. -/
theorem wide_flux_bound256 {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w5 N ∨ W = v5 N)
    {a : Field} (ha : Datum a) :
    |F W a| ≤ 256 * grad N a * energy W a := by
  obtain ⟨he, hp, hu⟩ := properties hN hw
  have hs : Summable (fun k => |W k| * ‖a k‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)) (ha.2 5)
  have hf : HasSum (fun x : Mode × Mode =>
      triad W x.1 x.2 (third x.1 x.2) * (a x.1 * a x.2 * a (third x.1 x.2)).re)
      (6 * F W a) := symmetrize ha he hs
  have hg := majorant_sum (wide_low_series ha.2 N) (ha.2.energy_series (w := W) hu)
    (low_norm_nonneg N a) (fun k => mul_nonneg (hp k) (sq_nonneg _))
  have ht : |6 * F W a| ≤ 256 * (6 * (grad N a * energy W a)) := by
    refine abs_sum_le hf (hg.mul_left 256) ?_
    rintro ⟨k,p⟩
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
    rw [_root_.norm_mul, _root_.norm_mul, ← mul_assoc, ← mul_assoc]
    exact wide_triad_bound hN hw k p (third k p) (closed k p)
      ‖a k‖ ‖a p‖ ‖a (third k p)‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)] at ht
  linarith only [ht]

/-- Flux estimate in the normalization used for the two balance laws. -/
theorem wide_flux_bound {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w5 N ∨ W = v5 N)
    {a : Field} (ha : Datum a) :
    |F W a| ≤ 512 * grad N a * energy W a := by
  linarith only [wide_flux_bound256 hN hw ha, abs_nonneg (F W a)]


end DSQG.Cascade.Wide
