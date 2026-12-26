/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Basin

/-!
# Comparison with a general reference field

Only the squared distance from the reference is charged the R^10 cost
in the low-frequency estimate. The reference need not lie on one shell.
-/

@[expose] public section
noncomputable section
namespace DSQG.Relative

variable {β ν R L : ℝ} {a b : Field}

private theorem rapid_sub (ha : Rapid a) (hb : Rapid b) : Rapid (b - a) := by
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => ?_) ((hb.summable_weight m).add (ha.summable_weight m))
  simp only [Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_nonneg m k)).trans_eq
    (mul_add _ _ _)

private theorem square_add (x y : ℂ) : ‖x + y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖x‖ - ‖y‖)]

private theorem sob_sub (ha : Rapid a) (hb : Rapid b) :
    sob 5 (b-a) ≤ 2 * (sob 5 b + sob 5 a) := by
  have hs (x : Field) (hx : Rapid x) :=
    hx.energy_series (w := fun k => weight 5 k^2) (weight_square 5)
  refine hasSum_le (fun k => ?_) (hs _ (rapid_sub ha hb)).hasSum
    (((hs _ hb).hasSum.add (hs _ ha).hasSum).mul_left 2)
  have h := square_add (b k) (-a k)
  rw [norm_neg, ← sub_eq_add_neg] at h
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (weight 5 k))).trans_eq (by ring)

private theorem gradient_add (ha : Rapid a) (hb : Rapid b) :
    (∑' k, weight 1 k * ‖b k‖) ≤
      (∑' k, weight 1 k * ‖(b-a) k‖) + (∑' k, weight 1 k * ‖a k‖) := by
  have HD := (rapid_sub ha hb).summable_weight 1
  refine hasSum_le (fun k => ?_) (hb.summable_weight 1).hasSum
    (HD.hasSum.add (ha.summable_weight 1).hasSum)
  have h := norm_add_le (b k - a k) (a k)
  rw [sub_add_cancel] at h
  exact (mul_le_mul_of_nonneg_left h (weight_nonneg 1 k)).trans_eq (mul_add _ _ _)

theorem gradient (ha : Rapid a) (hb : Rapid b) (hR : 1 ≤ R) (hL : 0 < L)
    (hg : (∑' k, weight 1 k * ‖a k‖) ≤ L) (hs : sob 5 a ≤ (R^3*L)^2)
    (hm : R^4 * mass (b-a) ≤ L^2) (ht : sob 5 b ≤ (256*R^3*L)^2) :
    (∑' k, weight 1 k * ‖b k‖) ≤ 32897*L := by
  have hd := rapid_sub ha hb
  have hmass : 0 ≤ mass (b-a) := tsum_nonneg fun _ => mul_nonneg zero_le_one (sq_nonneg _)
  have hm' := (le_mul_of_one_le_left hmass (one_le_pow₀ hR)).trans hm
  have hh : 0 ≤ ham (b-a) := tsum_nonneg fun k =>
    mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _)
  have he := (mul_le_mul_of_nonneg_left (sub_le_self (mass (b-a)) hh)
    (show 0 ≤ R^4 by positivity)).trans hm
  have hd' : sob 5 (b-a) ≤ (512*R^3*L)^2 := by
    linarith only [sob_sub ha hb, hs, ht, sq_nonneg (R^3*L)]
  linarith only [gradient_add ha hb, Basin.gradient hd hR hL hm' he hd', hg]

private theorem low_cost (hb : 0 < β) (hR : 1 ≤ R) (k : Mode) (z w : ℂ) :
    R^β * (weight 5 k ^ 2 * ‖z‖^2) ≤ weight 5 k ^ 2 * radius k ^ β * ‖z‖^2 +
      R^β * (2 * (weight 5 k ^ 2 * ‖w‖^2 + (2*R)^10 * (1 * ‖z-w‖^2))) := by
  have h0 := zero_le_one.trans hR
  have hp := Real.rpow_nonneg h0 β
  rcases le_total R (radius k) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_assoc, mul_comm (R^β)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h hb.le) (sq_nonneg _)) (sq_nonneg _)
  · refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (radius_nonneg _) _)) (sq_nonneg _)) (mul_le_mul_of_nonneg_left ?_ hp)
    have hw : weight 5 k^2 ≤ (2*R)^10 := by
      rw [weight, ← pow_mul]
      exact pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg _)) (by linarith) 10
    have hsq := square_add (z-w) w
    rw [sub_add_cancel] at hsq
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (weight 5 k)),
      mul_le_mul_of_nonneg_right hw (sq_nonneg ‖z-w‖)]

theorem loss (ha : Rapid a) (hb : Rapid b) (hβ : 0 < β) (hu : β ≤ 1) (hR : 1 ≤ R)
    (hs : sob 5 a ≤ (R^3*L)^2) (hm : R^4 * mass (b-a) ≤ L^2)
    (ht : sob 5 b = (256*R^3*L)^2) :
    R^β * sob 5 b ≤ 2 * sobLoss β 5 b := by
  have hsa := ha.energy_series (w := fun k => weight 5 k^2) (weight_square 5)
  have hsb := hb.energy_series (w := fun k => weight 5 k^2) (weight_square 5)
  have hd := hb.loss_series hβ hu (w := fun k => weight 5 k^2) (weight_square 5)
  have hmd := (rapid_sub ha hb).energy_series (w := fun _ => 1) (m := 0) (by simp [weight])
  have hlow : R^β * sob 5 b ≤ sobLoss β 5 b +
      R^β * (2 * (sob 5 a + (2*R)^10 * mass (b-a))) := by
    exact hasSum_le (fun k => low_cost hβ hR k (b k) (a k)) (hsb.hasSum.mul_left (R^β))
      (hd.hasSum.add (((hsa.hasSum.add (hmd.hasSum.mul_left ((2*R)^10))).mul_left 2).mul_left (R^β)))
  have hhi : 2 * (2 * (sob 5 a + (2*R)^10 * mass (b-a))) ≤ sob 5 b := by
    linarith only [ht, hs, mul_le_mul_of_nonneg_left hm (show 0 ≤ R^6 by positivity),
      sq_nonneg (R^3*L)]
  linarith only [hlow, mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg (zero_le_one.trans hR) β)]

theorem strict (ha : Rapid a) (hb : Datum b) (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hR : 1 ≤ R) (hL : 0 < L) (hsmall : 2^24 * L + 3*ν ≤ ν*R^β)
    (hg : (∑' k, weight 1 k * ‖a k‖) ≤ L) (hs : sob 5 a ≤ (R^3*L)^2)
    (hm : R^4 * mass (b-a) ≤ L^2) (ht : sob 5 b = (256*R^3*L)^2) :
    ν * sob 5 b + (∑' k, weight 5 k ^ 2 * pair (b k) (adv b b k)) < ν * sobLoss β 5 b := by
  have hg' := gradient ha hb.2 hR hL hg hs hm ht.le
  have hl := loss ha hb.2 hβ hu hR hs hm ht
  have hc := (le_abs_self _).trans (sob_commutator_bound 5 hb.2 hb.1)
  rw [show 2 * Commutator.coeff 5 = 160 by norm_num [Commutator.coeff]] at hc
  have hcoeff : 2 * (ν + 160 * ∑' k, weight 1 k * ‖b k‖) < ν * R^β := by
    linarith only [hn, hg', hsmall, hL]
  have hR' := zero_lt_one.trans_le hR
  have hp : 0 < sob 5 b := by rw [ht]; positivity
  linarith only [hc, mul_lt_mul_of_pos_right hcoeff hp, mul_le_mul_of_nonneg_left hl hn.le]

end DSQG.Relative
