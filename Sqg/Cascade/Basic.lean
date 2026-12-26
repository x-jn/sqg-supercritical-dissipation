/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs

/-!
# Truncated mass and Hamiltonian

The regularity hypothesis gives absolute convergence for both moments and
both dissipation rates on every compact interval of smooth existence. The
two comparisons at adjacent cutoffs hold term by term on the full lattice.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

theorem w_nonneg {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ w N k :=
  pow_nonneg (le_min (radius_nonneg k) hN) 3

theorem v_nonneg {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ v N k :=
  div_nonneg (w_nonneg hN k) (hN.trans (le_max_right _ _))

private theorem w_bound {N : ℝ} (hN : 1 ≤ N) (k : Mode) : |w N k| ≤ weight 3 k := by
  have h₀ := zero_le_one.trans hN
  rw [abs_of_nonneg (w_nonneg h₀ k)]
  exact pow_le_pow_left₀ (le_min (radius_nonneg k) h₀)
    ((min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)) 3

private theorem v_bound {N : ℝ} (hN : 1 ≤ N) (k : Mode) : |v N k| ≤ weight 3 k := by
  rw [v, div_eq_mul_inv, abs_mul]
  have hm : 1 ≤ max (radius k) N := hN.trans (le_max_right _ _)
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hm))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hm)).trans (w_bound hN k)

theorem Y_series {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun k => w N k * ‖a k‖^2) :=
  ha.energy_series (w_bound hN)

theorem Z_series {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun k => v N k * ‖a k‖^2) :=
  ha.energy_series (v_bound hN)

theorem D_series {a : Field} (ha : Rapid a) {N β : ℝ} (hN : 1 ≤ N)
    (hb : 0 < β) (hu : β ≤ 1) :
    Summable (fun k => w N k * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (w_bound hN)

theorem G_series {a : Field} (ha : Rapid a) {N β : ℝ} (hN : 1 ≤ N)
    (hb : 0 < β) (hu : β ≤ 1) :
    Summable (fun k => v N k * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (v_bound hN)

theorem Y_nonneg {N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ Y N a :=
  tsum_nonneg fun k => mul_nonneg (w_nonneg (zero_le_one.trans hN) k) (sq_nonneg _)

theorem Z_nonneg {N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ Z N a :=
  tsum_nonneg fun k => mul_nonneg (v_nonneg (zero_le_one.trans hN) k) (sq_nonneg _)

theorem D_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ D β N a :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (w_nonneg (zero_le_one.trans hN) k)
    (Real.rpow_nonneg (radius_nonneg k) β)) (sq_nonneg _)

theorem G_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ G β N a :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (v_nonneg (zero_le_one.trans hN) k)
    (Real.rpow_nonneg (radius_nonneg k) β)) (sq_nonneg _)

theorem Y_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (fun s => Y N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (w_bound hN)

theorem Z_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (fun s => Z N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (v_bound hN)

theorem Y_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Y N (f s)) (2 * (F (w N) (f t) - ν * D β N (f t))) t :=
  hf.weighted_deriv hb hu (w_bound hN) ht

theorem Z_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Z N (f s)) (2 * (F (v N) (f t) - ν * G β N (f t))) t :=
  hf.weighted_deriv hb hu (v_bound hN) ht

private theorem weight_loss {β N : ℝ} (hb : 0 < β) (hN : 1 ≤ N) (k : Mode) :
    N^β * (w (2*N) k - w N k) ≤ w (2*N) k * radius k ^ β := by
  have h₀ := zero_le_one.trans hN
  have h₂ : 0 ≤ 2 * N := by positivity
  rcases le_total (radius k) N with hk | hk
  · have he : w (2*N) k = w N k := by
      rw [w, w, min_eq_left hk, min_eq_left (by linarith : radius k ≤ 2*N)]
    rw [he, sub_self, mul_zero]
    exact mul_nonneg (w_nonneg h₀ k) (Real.rpow_nonneg (radius_nonneg _) _)
  calc
    _ ≤ N^β * w (2*N) k := mul_le_mul_of_nonneg_left
      (sub_le_self _ (w_nonneg h₀ k)) (Real.rpow_nonneg h₀ _)
    _ ≤ radius k ^ β * w (2*N) k :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h₀ hk hb.le) (w_nonneg h₂ _)
    _ = _ := mul_comm _ _

theorem D_lower {β N : ℝ} {a : Field} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hN : 1 ≤ N) : N^β * (Y (2*N) a - Y N a) ≤ D β (2*N) a := by
  have h₂ : 1 ≤ 2*N := by linarith
  refine hasSum_le (fun k => ?_)
    (((Y_series ha h₂).hasSum.sub (Y_series ha hN).hasSum).mul_left (N^β))
    (D_series ha h₂ hb hu).hasSum
  rw [← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_loss hb hN k) (sq_nonneg _)

private theorem weight_ratio {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    w (2*N) k ≤ 8 * w N k := by
  have hp : min (radius k) (2*N) ≤ 2 * min (radius k) N := by
    rcases le_total (radius k) N with hk | hk
    · rw [min_eq_left hk]
      exact (min_le_left _ _).trans (by linarith only [radius_nonneg k])
    · rw [min_eq_right hk]
      exact min_le_right _ _
  have h₂ : 0 ≤ 2*N := by linarith
  exact (pow_le_pow_left₀ (le_min (radius_nonneg k) h₂) hp 3).trans_eq (by
    rw [w, mul_pow]
    norm_num)

theorem Y_ratio {N : ℝ} {a : Field} (ha : Rapid a) (hN : 1 ≤ N) :
    Y (2*N) a ≤ 8 * Y N a := by
  refine hasSum_le (fun k => ?_) (Y_series ha (by linarith : 1 ≤ 2*N)).hasSum
    ((Y_series ha hN).hasSum.mul_left 8)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_ratio hN k) (sq_nonneg _)

/-- The denominator in the Hamiltonian weight is bounded below by N,
including at frequencies smaller than N. -/
theorem Z_le {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) : N * Z N a ≤ Y N a := by
  refine hasSum_le (fun k => ?_) ((Z_series ha hN).hasSum.mul_left N) (Y_series ha hN).hasSum
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm : 0 < max (radius k) N := (zero_lt_one.trans_le hN).trans_le (le_max_right _ _)
  calc
    _ ≤ max (radius k) N * v N k :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (v_nonneg (zero_le_one.trans hN) k)
    _ = _ := by rw [v, mul_div_cancel₀ _ hm.ne']

namespace Adjacent

private theorem pointwise {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    4 * w N k ≤ w (2*N) k + 3*N * v N k := by
  have hp := zero_lt_one.trans_le hN
  rcases le_total (radius k) N with hk | hk
  · have hcap : w (2*N) k = w N k := by
      rw [w, w, min_eq_left hk, min_eq_left (by linarith : radius k ≤ 2*N)]
    rw [hcap, v, max_eq_right hk, mul_assoc 3, mul_div_cancel₀ _ hp.ne']
    linarith
  have hr := hp.trans_le hk
  rcases le_total (radius k) (2*N) with hs | hs
  · unfold v w
    rw [min_eq_right hk, min_eq_left hs, max_eq_left hk]
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [add_mul, mul_assoc (3*N), div_mul_cancel₀ _ hr.ne']
    have hpoly : 0 ≤ (radius k - N)^2 * (radius k ^ 2 + 2*N*radius k + 3*N^2) := by
      positivity
    linarith only [hpoly]
  · refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (by positivity) (v_nonneg hp.le k))
    rw [w, w, min_eq_right hk, min_eq_right hs]
    linarith only [pow_nonneg hp.le 3]

/-- A slow increase across a pair of cutoffs forces the inverse moment
to retain a fixed fraction of the mass at the lower cutoff. -/
theorem compare {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    4 * Y N a ≤ Y (2*N) a + 3*N * Z N a := by
  refine hasSum_le (fun k => ?_) ((Y_series ha hN).hasSum.mul_left 4)
    ((Y_series ha (by linarith : 1 ≤ 2*N)).hasSum.add ((Z_series ha hN).hasSum.mul_left (3*N)))
  rw [← mul_assoc, ← mul_assoc (3*N), ← add_mul]
  exact mul_le_mul_of_nonneg_right (pointwise hN k) (sq_nonneg _)

theorem ratio {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N)
    (h : Y (2*N) a ≤ 2 * Y N a) : Y N a ≤ (3*N/2) * Z N a := by
  linarith only [compare ha hN, h]

end Adjacent

end DSQG.Cascade
