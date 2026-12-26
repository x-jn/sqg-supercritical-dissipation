/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Defs
import Sqg.Cascade.Gradient

/-! # Static comparisons for the truncated Hamiltonian -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Cascade

private theorem recover_w {M : ℝ} (hM : 1 ≤ M) (k : Mode) :
    max (radius k) M * v M k = w M k := by
  have hp := (zero_lt_one.trans_le hM).trans_le (le_max_right (radius k) M)
  rw [v, mul_div_cancel₀ _ hp.ne']

theorem U_nonneg {M : ℝ} (hM : 1 ≤ M) (a : Field) : 0 ≤ U M a :=
  mul_nonneg (zero_le_one.trans hM) (Z_nonneg hM a)

theorem U_mono {a : Field} (ha : Rapid a) {K M : ℝ} (hK : 1 ≤ K) (hk : K ≤ M) :
    U K a ≤ U M a := by
  have hM := hK.trans hk
  have hk₀ := zero_le_one.trans hK
  refine hasSum_le (fun k => ?_) ((Z_series ha hK).hasSum.mul_left K)
    ((Z_series ha hM).hasSum.mul_left M)
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hw : w K k ≤ w M k :=
    pow_le_pow_left₀ (le_min (radius_nonneg k) hk₀) (min_le_min_left _ hk) 3
  rcases le_total (radius k) M with h | h
  · calc
      _ ≤ max (radius k) K * v K k :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (v_nonneg hk₀ k)
      _ = w K k := recover_w hK k
      _ ≤ w M k := hw
      _ = _ := by rw [← recover_w hM k, max_eq_right h]
  · rw [v, v, max_eq_left (hk.trans h), max_eq_left h, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hk hw (w_nonneg hk₀ k) (zero_le_one.trans hM)) (radius_nonneg k)

theorem U_one {a : Field} (ha : Rapid a) : U 1 a ≤ mass a := by
  refine (Z_le ha (le_refl 1)).trans ?_
  have hs := ha.energy_series (w := fun _ => 1) (m := 0) (fun k => by simp [weight])
  refine hasSum_le (fun k => ?_) (Y_series ha (le_refl 1)).hasSum hs.hasSum
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (le_min (radius_nonneg k) zero_le_one) (min_le_right _ _) 3).trans_eq
    (one_pow _)

/-- The low-frequency gradient sees only modes where M v agrees with w. -/
theorem grad_U {a : Field} (ha : Rapid a) {M : ℝ} (hM : 1 ≤ M) :
    grad M a ≤ 64 * Real.sqrt (M * U M a) := by
  let b : Field := fun k => if radius k ≤ M then a k else 0
  have h₀ := zero_le_one.trans hM
  have hb : Rapid b := by
    intro m
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
      (fun k => ?_) (ha m)
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg m k)
    by_cases h : radius k ≤ M <;> simp [b, h]
  have hg : grad M a = grad M b := by
    refine tsum_congr (fun k => ?_)
    by_cases h : radius k ≤ M <;> simp [b, low, h]
  have hy : Y M b ≤ U M a := by
    refine hasSum_le (fun k => ?_) (Y_series hb hM).hasSum ((Z_series ha hM).hasSum.mul_left M)
    rw [← mul_assoc]
    by_cases h : radius k ≤ M
    · rw [← recover_w hM k, max_eq_right h]
      simp [b, h]
    · have hv := mul_nonneg (mul_nonneg h₀ (v_nonneg h₀ k)) (sq_nonneg ‖a k‖)
      simpa only [b, ite_eq_right h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hv
  rw [hg]
  exact (grad_bound hb hM).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy h₀)) (by norm_num))

theorem D_compare {a : Field} (ha : Rapid a) {β M L : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hM : 1 ≤ M) (hl : M ≤ L) :
    L^β * (Y M a - L * Z M a) ≤ D β M a := by
  have h₀ := zero_le_one.trans hM
  have hl₀ := h₀.trans hl
  refine hasSum_le (fun k => ?_)
    (((Y_series ha hM).hasSum.sub ((Z_series ha hM).hasSum.mul_left L)).mul_left (L^β))
    (D_series ha hM hb hu).hasSum
  rw [← mul_assoc L, ← sub_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases le_total (radius k) L with h | h
  · have hw : w M k ≤ L * v M k :=
      (recover_w hM k).symm.le.trans
        (mul_le_mul_of_nonneg_right (max_le h hl) (v_nonneg h₀ k))
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hl₀ β)
      (sub_nonpos.mpr hw)).trans
        (mul_nonneg (w_nonneg h₀ k) (Real.rpow_nonneg (radius_nonneg k) β))
  · calc
      _ ≤ L^β * w M k := mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg hl₀ (v_nonneg h₀ k))) (Real.rpow_nonneg hl₀ _)
      _ ≤ radius k ^ β * w M k :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hl₀ h hb.le) (w_nonneg h₀ k)
      _ = _ := mul_comm _ _

end DSQG.Floor
