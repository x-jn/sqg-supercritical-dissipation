/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Basic
public import Sqg.Rayleigh.Static

/-! # Comparisons of shear energy, dissipation and isotropic norms -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

variable {β h : ℝ} {a : Field}

lemma H_nonneg (h : ℝ) (a : Field) : 0 ≤ H h a :=
  tsum_nonneg (fun _ => mul_nonneg (w_nonneg _ _) (sq_nonneg _))

lemma Z_nonneg (β h : ℝ) (a : Field) : 0 ≤ Z β h a :=
  tsum_nonneg (fun _ => mul_nonneg (mul_nonneg (w_nonneg _ _)
    (Real.rpow_nonneg (radius_nonneg _) _)) (sq_nonneg _))

lemma H_sum (ha : Rapid a) (hh : 0 < h) (ht : h ≤ 1/4) :
    HasSum (fun k => w h k * ‖a k‖^2) (H h a) :=
  (ha.energy_series (w_bound hh ht)).hasSum

lemma Z_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4) :
    HasSum (fun k => w h k * radius k ^ β * ‖a k‖^2) (Z β h a) :=
  (ha.loss_series hb hu (w_bound hh ht)).hasSum

lemma H_le_Z (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4) :
    H h a ≤ Z β h a := by
  refine hasSum_le ?_ (H_sum ha hh ht) (Z_sum ha hb hu hh ht)
  intro k
  by_cases hk : k = 0
  · norm_num [hk, w, gap]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (w_nonneg _ _) (Real.one_le_rpow (one_le_radius hk) hb.le))
    (sq_nonneg _)

lemma amp_nonneg (h : ℝ) (a : Field) (k : Mode) : 0 ≤ amp h a k := by
  unfold amp
  split
  · exact mul_nonneg (pow_nonneg (rho_pos _ _).le _) (norm_nonneg _)
  · exact le_rfl

lemma loss_nonneg (β h : ℝ) (a : Field) (k : Mode) : 0 ≤ loss β h a k :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg _) _)

lemma amp_sq (h : ℝ) (a : Field) (k : Mode) :
    amp h a k ^ 2 ≤ 4 * (w h k * ‖a k‖^2) := by
  unfold amp
  split
  · rename_i hk
    rw [mul_pow, ← pow_mul, w, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg (rho_pos h k).le 6)
      (gap_lower hk)) (sq_nonneg _)
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (mul_nonneg (w_nonneg _ _) (sq_nonneg _))

lemma amp_sum (ha : Rapid a) (hh : 0 < h) (ht : h ≤ 1/4) :
    ∃ E : ℝ, HasSum (fun k => amp h a k ^ 2) E ∧ E ≤ 4 * H h a := by
  have hs := (H_sum ha hh ht).mul_left 4
  have he := (Summable.of_nonneg_of_le (fun k => sq_nonneg _) (amp_sq h a) hs.summable).hasSum
  exact ⟨_,he,hasSum_le (amp_sq h a) he hs⟩

lemma loss_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4) :
    ∃ L : ℝ, HasSum (loss β h a) L ∧ L ≤ 4 * Z β h a := by
  have hs := (Z_sum ha hb hu hh ht).mul_left 4
  have hd (k : Mode) : loss β h a k ≤ 4 * (w h k * radius k ^ β * ‖a k‖^2) := by
    refine (mul_le_mul_of_nonneg_right (amp_sq h a k)
      (Real.rpow_nonneg (radius_nonneg k) β)).trans_eq ?_
    ring
  have hev := (Summable.of_nonneg_of_le (loss_nonneg β h a) hd hs.summable).hasSum
  exact ⟨_,hev,hasSum_le hd hev hs⟩

private lemma mode_control (hh : 0 < h) (ht : h ≤ 1/4) (k : Mode) :
    weight 3 k ^ 2 ≤ (3 / h)^6 * (1 + 4 * w h k) := by
  rw [weight, ← pow_mul]
  have hc : 0 ≤ (3 / h) ^ 6 := by positivity
  rcases le_or_gt (radius k) 1 with hk | hk
  · have h2 : 1 + radius k ≤ 3 / h :=
      (show 1 + radius k ≤ 2 by linarith only [hk]).trans
        ((le_div_iff₀ hh).mpr (by linarith only [ht]))
    exact (pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg k)) h2 6).trans
      (le_mul_of_one_le_right hc (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (w_nonneg _ _))))
  have hbase : 1 + radius k ≤ 3 / h * rho h k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]
    linarith only [h_mul_radius hh ht k,ht,one_le_rho h k]
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg k)) hbase 6).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [w,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (gap_lower hk)

theorem sob_control (ha : Rapid a) (hh : 0 < h) (ht : h ≤ 1/4) :
    sob 3 a ≤ (3 / h)^6 * (mass a + 4 * H h a) := by
  have h₁ := Rayleigh.mass_sum ha
  have h₂ := (H_sum ha hh ht).mul_left 4
  refine hasSum_le ?_ (energy_sum ha) ((h₁.add h₂).mul_left ((3/h)^6))
  intro k
  refine (mul_le_mul_of_nonneg_right (mode_control hh ht k) (sq_nonneg ‖a k‖)).trans_eq ?_
  ring

end DSQG.Shear
