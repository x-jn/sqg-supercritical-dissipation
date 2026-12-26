/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds

/-!
# Absolute convergence and the two transport cancellations

The sum is indexed by output and velocity frequencies (k,p). Exchanging the
output with the advected frequency, or with the velocity frequency, gives
different skew identities. The second one uses the inverse-radius multiplier.
Both reindexings include the origin, where division by zero implements the
zero Riesz multiplier.
-/

@[expose] public section
noncomputable section
namespace DSQG

/-- Absolute convergence for a general weighted test field. -/
theorem summable_weighted_triad {a b c : Field} {w : Mode → ℝ}
    (ha : Rapid a) (hb : Rapid b) (hc : Summable (fun k => |w k| * ‖c k‖)) :
    Summable (fun kp : Mode × Mode =>
      w kp.1 * pair (c kp.1) (interaction a b kp.1 kp.2)) := by
  let i : Mode × Mode → Mode × Mode := fun kp => (kp.2, kp.1 - kp.2)
  have hi : Function.Injective i := by
    rintro ⟨k, p⟩ ⟨l, q⟩ h
    change (p, k - p) = (q, l - q) at h
    obtain ⟨rfl,hkl⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_injective hkl) rfl
  have hab := (ha.summable_norm.mul_of_nonneg hb.summable_radius (fun _ => norm_nonneg _)
    (fun k => mul_nonneg (radius_nonneg k) (norm_nonneg _))).comp_injective hi
  refine Summable.of_norm_bounded (hab.mul_left (∑' k, |w k| * ‖c k‖)) ?_
  rintro ⟨k, p⟩
  change ‖w k * (star (c k) * interaction a b k p).re‖ ≤
    (∑' t, |w t| * ‖c t‖) * (‖a p‖ * (radius (k-p) * ‖b (k-p)‖))
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_star, ← mul_assoc]
  have hn : ∀ k, 0 ≤ |w k| * ‖c k‖ := fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  exact mul_le_mul (hc.le_tsum k (fun i _ => hn i)) (norm_interaction_le a b k p)
    (norm_nonneg _) (tsum_nonneg hn)

theorem summable_triad {a b c : Field} (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) :
    Summable (fun kp : Mode × Mode => pair (c kp.1) (interaction a b kp.1 kp.2)) := by
  simpa using summable_weighted_triad (w := fun _ => 1) (c := c) ha hb
    (by simpa using hc.summable_norm)

theorem pair_adv_tsum {a b : Field} (ha : Rapid a) (hb : Rapid b) (x : ℂ) (k : Mode) :
    pair x (adv a b k) = ∑' p, pair x (interaction a b k p) := by
  exact (Complex.hasSum_re
    ((ha.summable_interaction hb k).hasSum.mul_left (star x))).tsum_eq.symm

theorem summable_pair_adv {a b c : Field} (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) :
    Summable (fun k => pair (c k) (adv a b k)) := by
  simp only [pair_adv_tsum ha hb]
  exact (summable_triad ha hb hc).prod

theorem summable_weighted_pair_adv {a b c : Field} {w : Mode → ℝ}
    (ha : Rapid a) (hb : Rapid b) (hc : Summable (fun k => |w k| * ‖c k‖)) :
    Summable (fun k => w k * pair (c k) (adv a b k)) := by
  simp only [pair_adv_tsum ha hb, ← tsum_mul_left]
  exact (summable_weighted_triad ha hb hc).prod

private lemma sumSkew (u v : Mode × Mode → ℝ)
    (hu : Summable u) (hv : Summable v)
    (e : Mode × Mode → Mode × Mode) (he : Function.Involutive e)
    (h : ∀ kp, u (e kp) = -v kp) :
    (∑' k, ∑' p, u (k,p)) = -(∑' k, ∑' p, v (k,p)) := by
  rw [← hu.tsum_prod, ← hv.tsum_prod, ← (he.toPerm e).tsum_eq u, ← tsum_neg]
  exact tsum_congr h

private lemma triadFactor (a b : Field) (x : ℂ) (k p : Mode) :
    pair x (interaction a b k p) =
      coupling p (k - p) * (star x * a p * b (k - p)).re := by
  unfold pair interaction
  rw [show star x * ((coupling p (k - p) : ℂ) * a p * b (k - p)) =
    (coupling p (k - p) : ℂ) * (star x * a p * b (k - p)) by ring]
  simp

private lemma conjugateTriad (x y z : ℂ) :
    (star z * star y * x).re = (star x * y * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_im, Complex.conj_re]
  ring

theorem adv_triad_flip {a : Field} (hra : RealMeanZero a) (b c : Field) (k p : Mode) :
    pair (c (k - p)) (interaction a b (k - p) (-p)) =
      -pair (b k) (interaction a c k p) := by
  have hw : wedge (-p) k = -wedge p (k - p) := by
    simp [wedge]
    ring
  rw [triadFactor, triadFactor, sub_neg_eq_add, sub_add_cancel, hra.2, conjugateTriad]
  simp only [coupling, hw, radius_neg, neg_div, neg_mul]

theorem ham_triad_flip {a c : Field} (hra : RealMeanZero a)
    (hrc : RealMeanZero c) (b : Field) (k p : Mode) :
    (radius (-p))⁻¹ * pair (c (-p)) (interaction a b (-p) (-k)) =
      -((radius k)⁻¹ * pair (a k) (interaction c b k p)) := by
  have hw : wedge (-k) (k - p) = -wedge p (k - p) := by
    simp [wedge]
    ring
  rw [triadFactor, triadFactor, neg_sub_neg, hrc.2, star_star, hra.2,
    mul_comm (c p) (star (a k))]
  simp only [coupling, hw, radius_neg, div_eq_mul_inv]
  ring

/-- Advection is skew in the scalar and test slots for a real velocity field. -/
theorem adv_skew {a b c : Field} (ha : Rapid a) (hb : Rapid b) (hc : Rapid c)
    (hra : RealMeanZero a) :
    (∑' k, pair (c k) (adv a b k)) = -(∑' k, pair (b k) (adv a c k)) := by
  simp only [pair_adv_tsum ha hb, pair_adv_tsum ha hc]
  refine sumSkew _ _ (summable_triad ha hb hc) (summable_triad ha hc hb)
    (fun kp => (kp.1 - kp.2, -kp.2)) ?_ ?_
  · rintro ⟨k,p⟩
    simp
  · rintro ⟨k,p⟩
    exact adv_triad_flip hra b c k p

/-- The nonlinear term drops out of the mass identity. -/
theorem adv_cancel {a b : Field} (ha : Rapid a) (hb : Rapid b) (hra : RealMeanZero a) :
    (∑' k, pair (b k) (adv a b k)) = 0 := by
  linarith only [adv_skew ha hb hb hra]

private lemma summableHamWeight {c : Field} (hc : Rapid c) :
    Summable (fun k => |(radius k)⁻¹| * ‖c k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (fun k => mul_le_of_le_one_left (norm_nonneg _) ?_) hc.summable_norm
  by_cases hk : k = 0
  · simp [hk]
  rw [abs_of_nonneg (inv_nonneg.mpr (radius_nonneg k))]
  exact inv_le_one_of_one_le₀ (one_le_radius hk)

/-- Testing against the inverse derivative exchanges velocity and test slots. -/
theorem ham_skew {a b c : Field} (ha : Rapid a) (hb : Rapid b) (hc : Rapid c)
    (hra : RealMeanZero a) (hrc : RealMeanZero c) :
    (∑' k, (radius k)⁻¹ * pair (c k) (adv a b k)) =
    -(∑' k, (radius k)⁻¹ * pair (a k) (adv c b k)) := by
  simp only [pair_adv_tsum ha hb, pair_adv_tsum hc hb, ← tsum_mul_left]
  refine sumSkew _ _ (summable_weighted_triad ha hb (summableHamWeight hc))
    (summable_weighted_triad hc hb (summableHamWeight ha)) (fun kp => (-kp.2, -kp.1)) ?_ ?_
  · rintro ⟨k,p⟩
    simp
  · rintro ⟨k,p⟩
    exact ham_triad_flip hra hrc b k p

/-- The nonlinear term drops out of the Hamiltonian identity. -/
theorem ham_cancel {a : Field} (ha : Rapid a) (hra : RealMeanZero a) :
    (∑' k, (radius k)⁻¹ * pair (a k) (adv a a k)) = 0 := by
  linarith only [ham_skew ha ha ha hra hra]

end DSQG
