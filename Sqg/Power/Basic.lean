/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Defs

/-!
# Positive powers of the truncated radius

The exponent 4 - β lies in [3,4) for every 0 < β ≤ 1. A polynomial majorant
of degree four gives absolute convergence for the moments and their time
derivatives. The same upper bound controls the factor 16 when the cutoff doubles.
-/

@[expose] public section
noncomputable section
namespace DSQG.Power

theorem w_nonneg (β : ℝ) {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ w β N k :=
  Real.rpow_nonneg (le_min (radius_nonneg k) hN) _

theorem v_nonneg (β : ℝ) {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ v β N k :=
  div_nonneg (w_nonneg β hN k) (hN.trans (le_max_right _ _))

private theorem w_bound {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) (k : Mode) :
    |w β N k| ≤ weight 4 k := by
  have h₀ := zero_le_one.trans hN
  have hr := radius_nonneg k
  rw [abs_of_nonneg (w_nonneg β h₀ k)]
  calc
    w β N k ≤ (1 + radius k)^(4-β) := Real.rpow_le_rpow (le_min hr h₀)
      ((min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)) (by linarith only [hu])
    _ ≤ (1 + radius k)^((4 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hr) (by norm_num; linarith)
    _ = _ := Real.rpow_natCast _ _

private theorem v_bound {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) (k : Mode) :
    |v β N k| ≤ weight 4 k := by
  rw [v, div_eq_mul_inv, abs_mul]
  have hm : 1 ≤ max (radius k) N := hN.trans (le_max_right _ _)
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hm))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hm)).trans
    (w_bound hb hu hN k)

theorem Y_series {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Summable (fun k => w β N k * ‖a k‖^2) :=
  ha.energy_series (w_bound hb hu hN)

theorem Z_series {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Summable (fun k => v β N k * ‖a k‖^2) :=
  ha.energy_series (v_bound hb hu hN)

theorem D_series {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Summable (fun k => w β N k * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (w_bound hb hu hN)

theorem G_series {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Summable (fun k => v β N k * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (v_bound hb hu hN)

theorem Y_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ Y β N a :=
  tsum_nonneg fun k => mul_nonneg (w_nonneg β (zero_le_one.trans hN) k) (sq_nonneg _)

theorem Z_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ Z β N a :=
  tsum_nonneg fun k => mul_nonneg (v_nonneg β (zero_le_one.trans hN) k) (sq_nonneg _)

theorem D_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ D β N a :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (w_nonneg β (zero_le_one.trans hN) k)
    (Real.rpow_nonneg (radius_nonneg k) β)) (sq_nonneg _)

theorem G_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ G β N a :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (v_nonneg β (zero_le_one.trans hN) k)
    (Real.rpow_nonneg (radius_nonneg k) β)) (sq_nonneg _)

theorem Y_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (fun s => Y β N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (w_bound hb hu hN)

theorem Z_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (fun s => Z β N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (v_bound hb hu hN)

theorem Y_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Y β N (f s)) (2 * (Cascade.F (w β N) (f t) - ν * D β N (f t))) t :=
  hf.weighted_deriv hb hu (w_bound hb hu hN) ht

theorem Z_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Z β N (f s)) (2 * (Cascade.F (v β N) (f t) - ν * G β N (f t))) t :=
  hf.weighted_deriv hb hu (v_bound hb hu hN) ht

private theorem weight_loss {β N : ℝ} (hb : 0 < β) (hN : 1 ≤ N) (k : Mode) :
    N^β * (w β (2*N) k - w β N k) ≤ w β (2*N) k * radius k ^ β := by
  have h₀ := zero_le_one.trans hN
  have h₂ : 0 ≤ 2 * N := by positivity
  rcases le_total (radius k) N with hk | hk
  · have he : w β (2*N) k = w β N k := by
      rw [w, w, min_eq_left hk, min_eq_left (by linarith : radius k ≤ 2*N)]
    rw [he, sub_self, mul_zero]
    exact mul_nonneg (w_nonneg β h₀ k) (Real.rpow_nonneg (radius_nonneg _) _)
  calc
    _ ≤ N^β * w β (2*N) k := mul_le_mul_of_nonneg_left
      (sub_le_self _ (w_nonneg β h₀ k)) (Real.rpow_nonneg h₀ _)
    _ ≤ radius k ^ β * w β (2*N) k :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h₀ hk hb.le) (w_nonneg β h₂ _)
    _ = _ := mul_comm _ _

theorem D_lower {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hN : 1 ≤ N) : N^β * (Y β (2*N) a - Y β N a) ≤ D β (2*N) a := by
  have h₂ : 1 ≤ 2*N := by linarith
  refine hasSum_le (fun k => ?_)
    (((Y_series ha hb hu h₂).hasSum.sub (Y_series ha hb hu hN).hasSum).mul_left (N^β))
    (D_series ha hb hu h₂).hasSum
  rw [← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_loss hb hN k) (sq_nonneg _)

private theorem weight_ratio {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) (k : Mode) :
    w β (2*N) k ≤ 16 * w β N k := by
  have hp : min (radius k) (2*N) ≤ 2 * min (radius k) N := by
    rcases le_total (radius k) N with hk | hk
    · rw [min_eq_left hk]
      exact (min_le_left _ _).trans (by linarith only [radius_nonneg k])
    · rw [min_eq_right hk]
      exact min_le_right _ _
  have h₂ : 0 ≤ 2*N := by linarith
  have hd : (2:ℝ)^(4-β) ≤ 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 4-β ≤ ((4:ℕ):ℝ) by norm_num; linarith)).trans_eq ?_
    rw [Real.rpow_natCast]
    norm_num
  refine (Real.rpow_le_rpow (le_min (radius_nonneg k) h₂) hp
    (show 0 ≤ 4-β by linarith only [hu])).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_min (radius_nonneg k) (zero_le_one.trans hN))]
  exact mul_le_mul_of_nonneg_right hd (w_nonneg β (zero_le_one.trans hN) k)

theorem Y_ratio {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Y β (2*N) a ≤ 16 * Y β N a := by
  refine hasSum_le (fun k => ?_) (Y_series ha hb hu (by linarith : 1 ≤ 2*N)).hasSum
    ((Y_series ha hb hu hN).hasSum.mul_left 16)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_ratio hb hu hN k) (sq_nonneg _)

/-- The denominator in the Hamiltonian weight is bounded below by N,
including at frequencies smaller than N. -/
theorem Z_le {a : Field} {β N : ℝ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    N * Z β N a ≤ Y β N a := by
  refine hasSum_le (fun k => ?_) ((Z_series ha hb hu hN).hasSum.mul_left N)
    (Y_series ha hb hu hN).hasSum
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm : 0 < max (radius k) N := (zero_lt_one.trans_le hN).trans_le (le_max_right _ _)
  calc
    _ ≤ max (radius k) N * v β N k :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (v_nonneg β (zero_le_one.trans hN) k)
    _ = _ := by rw [v, mul_div_cancel₀ _ hm.ne']

end DSQG.Power
