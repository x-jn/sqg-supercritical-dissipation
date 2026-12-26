/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Scales
public import Sqg.Power.Growth

/-! # Monotonicity of the truncated Hamiltonian and control on a nested interval -/
@[expose] public section
noncomputable section
namespace DSQG.Power
variable {β ν N M : ℝ}

private theorem recover_w (β : ℝ) {M : ℝ} (hM : 1 ≤ M) (k : Mode) :
    max (radius k) M * v β M k = w β M k := by
  have hp := (zero_lt_one.trans_le hM).trans_le (le_max_right (radius k) M)
  rw [v, mul_div_cancel₀ _ hp.ne']

theorem U_nonneg (β : ℝ) {M : ℝ} (hM : 1 ≤ M) (a : Field) : 0 ≤ U β M a :=
  mul_nonneg (zero_le_one.trans hM) (Z_nonneg (β := β) hM a)

theorem U_mono {a : Field} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) {K M : ℝ} (hK : 1 ≤ K) (hk : K ≤ M) :
    U β K a ≤ U β M a := by
  have hM := hK.trans hk
  have hk₀ := zero_le_one.trans hK
  refine hasSum_le (fun k => ?_) ((Z_series ha hb hu hK).hasSum.mul_left K)
    ((Z_series ha hb hu hM).hasSum.mul_left M)
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hw : w β K k ≤ w β M k :=
    Real.rpow_le_rpow (le_min (radius_nonneg k) hk₀) (min_le_min_left _ hk) (by linarith only [hu])
  rcases le_total (radius k) M with h | h
  · calc
      _ ≤ max (radius k) K * v β K k :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (v_nonneg β hk₀ k)
      _ = w β K k := recover_w β hK k
      _ ≤ w β M k := hw
      _ = _ := by rw [← recover_w β hM k, max_eq_right h]
  · rw [v, v, max_eq_left (hk.trans h), max_eq_left h, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hk hw (w_nonneg β hk₀ k) (zero_le_one.trans hM)) (radius_nonneg k)

theorem U_one {a : Field} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) : U β 1 a ≤ mass a := by
  refine (Z_le ha hb hu (le_refl 1)).trans ?_
  have hs := ha.energy_series (w := fun _ => 1) (m := 0) (fun k => by simp [weight])
  refine hasSum_le (fun k => ?_) (Y_series ha hb hu (le_refl 1)).hasSum hs.hasSum
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (Real.rpow_le_rpow (le_min (radius_nonneg k) zero_le_one) (min_le_right _ _)
    (by linarith only [hu] : 0 ≤ 4 - β)).trans_eq (Real.one_rpow _)

theorem gradient {a : Field} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hN : 0 < N) (hM : 1 ≤ M) (h : U β M a ≤ allowance β ν N) :
    1024 * Cascade.grad M a ≤ rate β ν N M := by
  have hp := zero_lt_one.trans_le hM
  have hs := size_pos hb hn
  have hg := gap_pos hb
  have ho := Window.omega_positive β hp hN
  have hr := stepRadius_pos hb
  have hw := width_pos hb
  have h' : U β M a ≤ level β ν N :=
    h.trans (div_le_self (level_pos hb hn hN).le (by linarith only [stepRadius_ge hb]))
  have hx : Real.sqrt (M^β * U β M a) ≤ size β ν * omega β N M := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hp.le _)).trans_eq ?_
    rw [mul_pow,omega,Real.sq_sqrt (by positivity),level]
    ring
  have hc : 1024 * (64 / gap β) * size β ν ≤ ν := by
    have hnext : ν / (16 * width β) ≤ ν :=
      div_le_self hn.le (by linarith only [width_ge hb hu])
    linarith only [(growth_cost hb hu hn).trans hnext, hn]
  calc
    _ ≤ 1024 * (64 / gap β * Real.sqrt (M^β * U β M a)) :=
      mul_le_mul_of_nonneg_left (grad_bound hb hu hM ha) (by norm_num)
    _ ≤ 1024 * (64 / gap β * (size β ν * omega β N M)) := by gcongr
    _ = (1024 * (64 / gap β) * size β ν) * omega β N M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc ho.le

end DSQG.Power
