/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.FluxSymmetry
public import Sqg.Cascade.Geometry

/-!
# Low-frequency control of the flux of the paired moments

Each ordered product in the pointwise majorant has total equal to the
filtered gradient times the weighted energy. The factor of six from these
products is exactly canceled by the factor in the symmetrized flux.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

open FluxData

private lemma properties {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N) :
    (∀ k, W (-k) = W k) ∧ (∀ k, 0 ≤ W k) ∧ (∀ k, |W k| ≤ weight 3 k) := by
  have hmin (k : Mode) : 0 ≤ min (radius k) N :=
    le_min (radius_nonneg k) (zero_le_one.trans hN)
  have hpos (k : Mode) : 0 ≤ w N k := pow_nonneg (hmin k) _
  have hmax (k : Mode) : 1 ≤ max (radius k) N := hN.trans (le_max_right _ _)
  have hv (k : Mode) : 0 ≤ v N k := div_nonneg (hpos k) (zero_le_one.trans (hmax k))
  have hub (k : Mode) : w N k ≤ weight 3 k :=
    pow_le_pow_left₀ (hmin k) ((min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)) 3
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
theorem flux_bound64 {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {a : Field} (ha : Datum a) :
    |F W a| ≤ 64 * grad N a * energy W a := by
  obtain ⟨he, hp, hu⟩ := properties hN hw
  have hs : Summable (fun k => |W k| * ‖a k‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)) (ha.2 3)
  have hf : HasSum (fun x : Mode × Mode =>
      triad W x.1 x.2 (third x.1 x.2) * (a x.1 * a x.2 * a (third x.1 x.2)).re)
      (6 * F W a) := symmetrize ha he hs
  have hg := majorant_sum (low_series ha.2 N) (ha.2.energy_series (w := W) hu)
    (low_norm_nonneg N a) (fun k => mul_nonneg (hp k) (sq_nonneg _))
  have ht : |6 * F W a| ≤ 64 * (6 * (grad N a * energy W a)) := by
    refine abs_sum_le hf (hg.mul_left 64) ?_
    rintro ⟨k,p⟩
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
    rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
    exact triad_bound hN hw k p (third k p) (closed k p)
      ‖a k‖ ‖a p‖ ‖a (third k p)‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)] at ht
  linarith only [ht]

/-- Flux estimate in the normalization used for the two balance laws. -/
theorem flux_bound {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {a : Field} (ha : Datum a) :
    |F W a| ≤ 512 * grad N a * energy W a := by
  linarith only [flux_bound64 hN hw ha, abs_nonneg (F W a)]

end DSQG.Cascade
