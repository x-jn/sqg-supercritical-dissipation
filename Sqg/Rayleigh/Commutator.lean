/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Trace

/-!
# Two mixed transport estimates for backward uniqueness

The test scalar d is allowed to have arbitrarily large gradients.
Only a first absolute Fourier moment of the reference scalar a occurs.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

variable {a d : Field}

def firstMom (a : Field) : ℝ := ∑' p, radius p * ‖a p‖

private def subtractShift : Mode × Mode ≃ Mode × Mode where
  toFun z := (z.1 - z.2, z.2)
  invFun z := (z.1 + z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

private theorem shifted_pair {U V : Mode → ℝ} (hU : Summable U) (hV : Summable V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) {G : Mode → Mode → ℝ}
    (h : ∀ k p, |G k p| ≤ U p * (V k + V (k-p)) / 2) :
    |∑' k, ∑' p, G k p| ≤ (∑' p, U p) * ∑' k, V k := by
  let P : Mode × Mode → ℝ := fun kp => U kp.2 * V kp.1
  have hP : Summable P :=
    (Equiv.prodComm Mode Mode).summable_iff.mpr (hU.mul_of_nonneg hV hu hv)
  have hQ : Summable (P ∘ subtractShift) := subtractShift.summable_iff.mpr hP
  have hB := (hP.add hQ).div_const 2
  have h' (kp : Mode × Mode) :
      ‖G kp.1 kp.2‖ ≤ (P kp + (P ∘ subtractShift) kp) / 2 := by
    rw [Real.norm_eq_abs]
    apply (h _ _).trans
    exact le_of_eq (by simp only [P, Function.comp_apply, subtractShift,
      Equiv.coe_fn_mk, mul_add])
  have hG : Summable (fun kp : Mode × Mode => G kp.1 kp.2) := hB.of_norm_bounded h'
  change |∑' k, ∑' p, G (k,p).1 (k,p).2| ≤ _
  rw [← hG.tsum_prod, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hG.norm).trans ((hG.norm.tsum_le_tsum h' hB).trans ?_)
  rw [tsum_div_const, hP.tsum_add hQ, show (∑' z, (P ∘ subtractShift) z) = (∑' z, P z)
    from subtractShift.tsum_eq P, hP.tsum_prod]
  simp only [P, tsum_mul_right, tsum_mul_left]
  exact le_of_eq (by ring)

theorem mass_error (ha : Rapid a) (hd : Rapid d) :
    |∑' k, pair (d k) (adv d a k)| ≤ firstMom a * mass d := by
  have himp (k : Mode) :
      pair (d k) (adv d a k) = ∑' p, pair (d k) (interaction d a k (k-p)) := by
    rw [pair_adv_tsum hd ha]
    exact ((Equiv.subLeft k).tsum_eq (fun p => pair (d k) (interaction d a k p))).symm
  simp only [himp, firstMom, mass, energy, one_mul]
  refine shifted_pair ha.summable_radius (mass_sum hd).summable
    (fun p => mul_nonneg (radius_nonneg _) (norm_nonneg _)) (fun _ => sq_nonneg _)
    (G := fun k p => pair (d k) (interaction d a k (k-p))) ?_
  intro k p
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  refine (mul_le_mul_of_nonneg_left (norm_interaction_le _ _ _ _) (norm_nonneg _)).trans ?_
  rw [sub_sub_cancel]
  linarith only [mul_nonneg (mul_nonneg (radius_nonneg p) (norm_nonneg (a p)))
    (sq_nonneg (‖d k‖ - ‖d (k-p)‖))]

private lemma gap_bound {r s v A : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : |s-r| ≤ v) (ha : |A| ≤ s) : |r⁻¹ - s⁻¹| * |A| ≤ v * r⁻¹ := by
  calc
    _ ≤ |r⁻¹ - s⁻¹| * s := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = |(s-r) * r⁻¹| := by
      rw [show (s-r) * r⁻¹ = (r⁻¹ - s⁻¹) * s by
        rw [sub_mul, sub_mul, mul_inv_cancel₀ hr.ne', inv_mul_cancel₀ hs.ne', mul_comm]]
      rw [abs_mul, abs_of_pos hs]
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
      exact mul_le_mul_of_nonneg_right hd (inv_pos.mpr hr).le

private lemma dual_pointwise (a : Field) (hd : d 0 = 0) (k p : Mode) :
    |((radius k)⁻¹ - (radius (k-p))⁻¹) * pair (d k) (interaction a d k p)| ≤
      radius p * ‖a p‖ * ((radius k)⁻¹ * ‖d k‖^2 +
        (radius (k-p))⁻¹ * ‖d (k-p)‖^2) / 2 := by
  have hrp := radius_nonneg p
  have hrk := radius_nonneg k
  have hrq := radius_nonneg (k-p)
  by_cases hk : k = 0
  · rw [show d k = 0 by rw [hk, hd], show pair 0 (interaction a d k p) = 0 by simp [pair],
      mul_zero, abs_zero]
    positivity
  by_cases hq : k-p = 0
  · rw [show interaction a d k p = 0 by simp [interaction, hq, hd],
      show pair (d k) 0 = 0 by simp [pair], mul_zero, abs_zero]
    positivity
  have rk := zero_lt_one.trans_le (one_le_radius hk)
  have rq := zero_lt_one.trans_le (one_le_radius hq)
  have hdif : |radius (k-p) - radius k| ≤ radius p := by
    rw [abs_le]
    constructor
    · have h := radius_add_le (k-p) p
      rw [sub_add_cancel] at h
      linarith only [h]
    · have h := radius_add_le k (-p)
      rw [radius_neg, ← sub_eq_add_neg] at h
      linarith only [h]
  have hl := gap_bound rk rq hdif (abs_coupling_le p (k-p))
  have hc : |coupling p (k-p)| ≤ radius k := by
    simpa only [add_sub_cancel] using coupling_output p (k-p)
  have hr := gap_bound rq rk ((abs_sub_comm _ _).le.trans hdif) hc
  rw [abs_sub_comm (radius (k-p))⁻¹ (radius k)⁻¹] at hr
  let B := |(radius k)⁻¹ - (radius (k-p))⁻¹| * |coupling p (k-p)|
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hh : B * ‖d k‖ * ‖d (k-p)‖ ≤
      radius p * ((radius k)⁻¹ * ‖d k‖^2 + (radius (k-p))⁻¹ * ‖d (k-p)‖^2) / 2 := by
    change B ≤ _ at hl hr
    linarith only [mul_nonneg hB (sq_nonneg (‖d k‖ - ‖d (k-p)‖)),
      mul_le_mul_of_nonneg_right hl (sq_nonneg ‖d k‖),
      mul_le_mul_of_nonneg_right hr (sq_nonneg ‖d (k-p)‖)]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_star, interaction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = B * ‖d k‖ * ‖d (k-p)‖ * ‖a p‖ := by unfold B; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (a p))]

/-- The inverse-radius multiplier difference absorbs the derivative on d.
The constant corresponds to the full time derivative of the squared norm. -/
theorem ham_error (ha : Datum a) (hd : Datum d) :
    |2 * ∑' k, (radius k)⁻¹ * pair (d k) (adv a d k)| ≤ firstMom a * ham d := by
  let X := fun kp : Mode × Mode => (radius kp.1)⁻¹ *
      pair (d kp.1) (interaction a d kp.1 kp.2)
  have hw : Summable (fun k => |(radius k)⁻¹| * ‖d k‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun k => mul_le_of_le_one_left (norm_nonneg _) (inv_radius_abs_le k)) hd.2.summable_norm
  have hs : Summable X := summable_weighted_triad ha.2 hd.2 hw
  let F := fun kp : Mode × Mode => (kp.1 - kp.2, -kp.2)
  have hF : Function.Involutive F := by
    rintro ⟨k,p⟩
    simp [F]
  let e := hF.toPerm F
  let G := fun k p : Mode =>
    ((radius k)⁻¹ - (radius (k-p))⁻¹) * pair (d k) (interaction a d k p)
  have he (k p : Mode) : X (k,p) + (X ∘ e) (k,p) = G k p := by
    change (radius k)⁻¹ * pair (d k) (interaction a d k p) +
      (radius (k-p))⁻¹ * pair (d (k-p)) (interaction a d (k-p) (-p)) = _
    rw [adv_triad_flip ha.1, mul_neg, ← sub_eq_add_neg, ← sub_mul]
  have heq : 2 * ∑' k, (radius k)⁻¹ * pair (d k) (adv a d k) =
      ∑' k, ∑' p, G k p := by
    have hflip : Summable (X ∘ e) := e.summable_iff.mpr hs
    calc
      _ = 2 * ∑' kp, X kp := by
        rw [hs.tsum_prod]
        simp only [X, pair_adv_tsum ha.2 hd.2, ← tsum_mul_left]
      _ = ∑' kp, (X kp + (X ∘ e) kp) := by
        rw [hs.tsum_add hflip, show (∑' z, (X ∘ e) z) = ∑' z, X z from e.tsum_eq X, two_mul]
      _ = _ := by
        rw [(hs.add hflip).tsum_prod]
        exact tsum_congr (fun k => tsum_congr (he k))
  rw [heq]
  exact shifted_pair ha.2.summable_radius (ham_sum hd.2).summable
    (fun p => mul_nonneg (radius_nonneg _) (norm_nonneg _))
    (fun _ => mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))
    (G := G) (dual_pointwise a hd.1.1)

end DSQG.Rayleigh
