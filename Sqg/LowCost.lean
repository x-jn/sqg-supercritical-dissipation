/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Balances

/-!
# A lower bound for the dissipation of a high moment

Only a fixed, unweighted mass cost is paid for the bottom of the spectrum.
The factor N^10 multiplies the excess, which vanishes on the first shell.
-/

@[expose] public section
noncomputable section
namespace DSQG
namespace LowCost

private theorem low_mode {N : ℝ} (hN : 1 ≤ N) (k : Mode) (h : radius k < N) :
    weight 5 k ^ 2 ≤ 65536 * (1 + N^10 * (1 - (radius k)⁻¹)) := by
  have h0 := radius_nonneg k
  have hpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [weight, ← pow_mul]
  by_cases hsmall : radius k ≤ 2
  · have hr : 1 + radius k ≤ 3 := by linarith
    have h10 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + radius k) hr (5*2)
    have hex : 0 ≤ N^10 * (1 - (radius k)⁻¹) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (inv_radius_le _))
    refine h10.trans ?_
    norm_num
    linarith only [hex]
  · have hr : 1 + radius k ≤ 2 * N := by linarith
    have h10 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + radius k) hr (5*2)
    rw [mul_pow] at h10
    have hinv : (radius k)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have he := mul_le_mul_of_nonneg_left hinv (pow_nonneg hpos.le 10)
    refine h10.trans ?_
    norm_num
    linarith only [he, pow_nonneg hpos.le 10]

private theorem mode {β N : ℝ} (hb : 0 < β) (hN : 1 ≤ N) (k : Mode) (z : ℂ) :
    N ^ β * (weight 5 k ^ 2 * ‖z‖^2) ≤
      weight 5 k ^ 2 * radius k ^ β * ‖z‖^2 +
        N ^ β * (65536 * (1 * ‖z‖^2 + N^10 * (1 * ‖z‖^2 - (radius k)⁻¹ * ‖z‖^2))) := by
  have hN0 := zero_le_one.trans hN
  have hbN := Real.rpow_nonneg hN0 β
  have he : 0 ≤ 1 * ‖z‖^2 - (radius k)⁻¹ * ‖z‖^2 :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (inv_radius_le _) (sq_nonneg _))
  rcases lt_or_ge (radius k) N with h | h
  · apply le_add_of_nonneg_of_le
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg _) _))
        (sq_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hbN
    exact (mul_le_mul_of_nonneg_right (low_mode hN k h) (sq_nonneg ‖z‖)).trans_eq (by ring)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← mul_assoc, mul_comm (N^β)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0 h hb.le) (sq_nonneg _)) (sq_nonneg _)

end LowCost

theorem sob_loss_lower {a : Field} (ha : Rapid a) {β N : ℝ}
    (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    N ^ β * sob 5 a ≤ sobLoss β 5 a + N ^ β * (65536 * (mass a + N^10 * excess a)) := by
  have hm := ha.energy_series (w := fun _ => 1) (m := 0) (by simp [weight])
  have hh := ha.energy_series (w := fun k => (radius k)⁻¹) (m := 0)
    (fun k => by simpa [weight] using inv_radius_abs_le k)
  have hs := ha.energy_series (w := fun k => weight 5 k ^ 2) (weight_square 5)
  have hd := ha.loss_series hb hu (w := fun k => weight 5 k ^ 2) (weight_square 5)
  have lhs := hs.hasSum.mul_left (N^β)
  have rhs' := hd.hasSum.add (((hm.hasSum.add
    ((hm.hasSum.sub hh.hasSum).mul_left (N^10))).mul_left 65536).mul_left (N^β))
  exact hasSum_le (fun k => LowCost.mode hb hN k (a k)) lhs rhs'

end DSQG
