/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.FluxSymmetry
public import Sqg.Power.Geometry

/-!
# Transfer estimate at every exponent in the dissipative range

Each ordered product in the pointwise majorant has total equal to the
filtered gradient times the weighted energy. The factor of six from these
products is exactly canceled by the factor in the symmetrized flux.
-/

@[expose] public section
noncomputable section
namespace DSQG.Power

open Cascade (low triad)
open Cascade.FluxData

private lemma properties {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N) :
    (∀ k, W (-k) = W k) ∧ (∀ k, 0 ≤ W k) ∧ (∀ k, |W k| ≤ weight 4 k) := by
  have hmin (k : Mode) : 0 ≤ min (radius k) N :=
    le_min (radius_nonneg k) (zero_le_one.trans hN)
  have hpos (k : Mode) : 0 ≤ w β N k := Real.rpow_nonneg (hmin k) _
  have hmax (k : Mode) : 1 ≤ max (radius k) N := hN.trans (le_max_right _ _)
  have hv (k : Mode) : 0 ≤ v β N k := div_nonneg (hpos k) (zero_le_one.trans (hmax k))
  have hub (k : Mode) : w β N k ≤ weight 4 k := by
    calc
      _ ≤ (1 + radius k) ^ (4-β) := Real.rpow_le_rpow (hmin k)
        ((min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)) (by linarith only [hu])
      _ ≤ (1 + radius k) ^ (↑(4:ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (radius_nonneg k))
          (by norm_num; linarith only [hb])
      _ = _ := Real.rpow_natCast _ 4
  rcases hw with rfl | rfl
  · exact ⟨fun k => by simp [w], hpos, fun k => by rw [abs_of_nonneg (hpos k)]; exact hub k⟩
  · refine ⟨fun k => by simp [v,w], hv, ?_⟩
    intro k
    rw [abs_of_nonneg (hv k), v, div_eq_mul_inv]
    exact (mul_le_of_le_one_right (hpos k) (inv_le_one_of_one_le₀ (hmax k))).trans (hub k)

private lemma low_norm_nonneg (N : ℝ) (a : Field) (k : Mode) : 0 ≤ low N k * ‖a k‖ := by
  apply mul_nonneg _ (norm_nonneg _)
  unfold low
  split
  · exact radius_nonneg _
  · exact le_rfl

private lemma low_series {a : Field} (ha : Rapid a) (N : ℝ) :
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
theorem flux_bound16 {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N)
    {a : Field} (ha : Datum a) :
    |Cascade.F W a| ≤ 16 * Cascade.grad N a * energy W a := by
  obtain ⟨he, hp, hwgt⟩ := properties hb hu hN hw
  have hs : Summable (fun k => |W k| * ‖a k‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (hwgt k) (norm_nonneg _)) (ha.2 4)
  have hf : HasSum (fun x : Mode × Mode =>
      triad W x.1 x.2 (third x.1 x.2) * (a x.1 * a x.2 * a (third x.1 x.2)).re)
      (6 * Cascade.F W a) := symmetrize ha he hs
  have hg := majorant_sum (low_series ha.2 N) (ha.2.energy_series (w := W) hwgt)
    (low_norm_nonneg N a) (fun k => mul_nonneg (hp k) (sq_nonneg _))
  have ht : |6 * Cascade.F W a| ≤ 16 * (6 * (Cascade.grad N a * energy W a)) := by
    refine abs_sum_le hf (hg.mul_left 16) ?_
    rintro ⟨k,p⟩
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
    rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
    exact triad_bound hb hu hN hw k p (third k p) (closed k p)
      ‖a k‖ ‖a p‖ ‖a (third k p)‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)] at ht
  linarith only [ht]

/-- Flux estimate in the normalization used for the two balance laws. -/
theorem flux_bound {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N)
    {a : Field} (ha : Datum a) :
    |Cascade.F W a| ≤ 512 * Cascade.grad N a * energy W a := by
  linarith only [flux_bound16 hb hu hN hw ha, abs_nonneg (Cascade.F W a)]

end DSQG.Power
