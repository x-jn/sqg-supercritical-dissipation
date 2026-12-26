/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Basic

/-!
# A trilinear bound away from the first shell

On a triple of radii greater than one, the weight gap is affine in the
reciprocal radius. Its determinant therefore vanishes. Subtracting this
identity times the middle argument's sixth power leaves two differences
of powers. The ordering in this file concerns the flat weight only.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear

open DSQG.Directed

private lemma rotate_third (p q : Mode) : third q (third p q) = p := by
  ext <;> simp [third]

private lemma rotate_wedge (p q : Mode) : wedge q (third p q) = wedge p q := by
  simp [wedge, third]
  ring

/-- The reciprocal-radius difference times the wedge costs at most
the length of the opposite frequency. -/
private lemma reciprocal_bound {p q : Mode} (hp : 1 < radius p) (hq : 1 < radius q) :
    |((radius p)⁻¹ - (radius q)⁻¹) * wedge p q| ≤ radius (third p q) := by
  have hx := zero_lt_one.trans hp
  have hy := zero_lt_one.trans hq
  have hd : |radius q - radius p| ≤ radius (third p q) := by
    have hl := radius_add_le (-p) (p+q)
    have hr := radius_add_le (p+q) (-q)
    rw [neg_add_cancel_left, radius_neg] at hl
    rw [add_neg_cancel_right, radius_neg] at hr
    rw [third, radius_neg, abs_le]
    constructor <;> linarith only [hl,hr]
  have hid : (radius p)⁻¹ - (radius q)⁻¹ =
      (radius q - radius p) / (radius p * radius q) := by
    field_simp
  rw [hid, abs_mul, abs_div, abs_of_pos (mul_pos hx hy)]
  refine (mul_le_mul_of_nonneg_left (abs_wedge_le p q) (by positivity)).trans ?_
  rw [div_mul_cancel₀ _ (mul_pos hx hy).ne']
  exact hd

private lemma regroup (h : ℝ) {p q r : Mode}
    (hp : 1 < radius p) (hq : 1 < radius q) (hr : 1 < radius r) :
    coeff h p q r * wedge p q =
      (rho h r ^ 6 - rho h q ^ 6) * gap r *
        (((radius p)⁻¹ - (radius q)⁻¹) * wedge p q) +
      (rho h p ^ 6 - rho h q ^ 6) * gap p *
        (((radius q)⁻¹ - (radius r)⁻¹) * wedge p q) := by
  simp only [coeff, w, gap, ite_eq_left hp, ite_eq_left hq, ite_eq_left hr]
  ring

private lemma reduced (h : ℝ) {p q : Mode} (hp : 1 < radius p) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) :
    |coeff h p q (third p q) * wedge p q| ≤
      |rho h (third p q) ^ 6 - rho h q ^ 6| * radius (third p q) +
      |rho h p ^ 6 - rho h q ^ 6| * radius p := by
  have ha := reciprocal_bound hp hq
  have hb := reciprocal_bound hq hr
  rw [rotate_third, rotate_wedge] at hb
  rw [regroup h hp hq hr]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (gap_nonneg _)]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (gap_le _)) ha
      (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_nonneg (gap_nonneg _)]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (gap_le _)) hb
      (abs_nonneg _) (abs_nonneg _)

/-- The two larger flat radii differ by at most the smallest one. -/
private lemma sixth_bound {u v t A x z : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hut : u ≤ t)
    (htv : |t-v| ≤ u) (hA : 0 ≤ A) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hx : x ≤ 4*A*u) (hz : z ≤ 2*A*t) :
    |t^6-v^6| * z + |u^6-v^6| * x ≤ 128 * A * u * v^3 * t^3 := by
  let L := max t v
  have hv := hu.trans huv
  have ht := hu.trans hut
  have hL : 0 ≤ L := ht.trans (le_max_left _ _)
  have h2 : L^2 ≤ 2*v*t := by
    rcases le_total v t with h | h
    · rw [show L = t from max_eq_left h, sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp htv).2, huv]) ht
    · rw [show L = v from max_eq_right h, sq]
      refine (mul_le_mul_of_nonneg_right
        (show v ≤ 2*t by linarith only [(abs_le.mp htv).1, hut]) hv).trans_eq ?_
      ring
  have h6 : L^6 ≤ 8 * v^3 * t^3 := by
    calc
      _ = (L^2)^3 := by ring
      _ ≤ (2*v*t)^3 := pow_le_pow_left₀ (sq_nonneg _) h2 3
      _ = _ := by ring
  have hdiff : |t^6-v^6| ≤ u * 6 * L^5 := by
    have h := abs_pow_sub_pow_le t v 6
    rw [abs_of_nonneg ht, abs_of_nonneg hv] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htv (by norm_num)) (pow_nonneg hL _))
  have hlow : |u^6-v^6| ≤ L^6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv 6)), neg_sub]
    exact (sub_le_self _ (pow_nonneg hu _)).trans
      (pow_le_pow_left₀ hv (le_max_right t v) _)
  calc
    _ ≤ u * 6 * L^5 * (2*A*L) + L^6 * (4*A*u) := by
        exact add_le_add (mul_le_mul hdiff
          (hz.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
          hz0 (by positivity)) (mul_le_mul hlow hx hx0 (by positivity))
    _ = 16 * A * u * L^6 := by ring
    _ ≤ 16 * A * u * (8 * v^3 * t^3) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

private lemma radius_power {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) (p q : Mode) :
    radius p ^ β ≤ 2 * (radius q ^ β + radius (third p q) ^ β) := by
  let r := third p q
  let R := max (radius q) (radius r)
  have hq := radius_nonneg q
  have hr := radius_nonneg r
  have hR : 0 ≤ R := hq.trans (le_max_left _ _)
  have htri : radius p ≤ radius q + radius r := by
    have he : -(q+r) = p := rotate_third p q
    have h := radius_add_le q r
    rwa [← radius_neg (q+r), he] at h
  have hmax : radius p ≤ 2*R := by
    linarith only [htri, show radius q ≤ R from le_max_left _ _,
      show radius r ≤ R from le_max_right _ _]
  have hpow : R^β ≤ radius q ^ β + radius r ^ β := by
    rcases le_total (radius q) (radius r) with h | h
    · rw [show R = radius r from max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hq _)
    · rw [show R = radius q from max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hr _)
  refine (Real.rpow_le_rpow (radius_nonneg p) hmax hb.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR]
  exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (Real.rpow_one _)) hpow
      (Real.rpow_nonneg hR _) (by norm_num)

private lemma coefficient_bound {β h : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) {p q : Mode} (hp : 1 < radius p)
    (hq : 1 < radius q) (hr : 1 < radius (third p q))
    (huq : rho h p ≤ rho h q) (hur : rho h p ≤ rho h (third p q)) :
    |coeff h p q (third p q) * wedge p q| ≤
      128 * (alpha β h * (radius q ^ β + radius (third p q) ^ β)) *
        rho h p * rho h q ^ 3 * rho h (third p q) ^ 3 := by
  have ha := zero_le_one.trans (alpha_ge hu hh ht)
  have hy := Real.rpow_nonneg (radius_nonneg q) β
  have hz := Real.rpow_nonneg (radius_nonneg (third p q)) β
  have hv := rho_pos h p
  have hw := rho_pos h (third p q)
  refine (reduced h hp hq hr).trans (sixth_bound hv.le huq hur (rho_diff hh p q)
    (mul_nonneg ha (add_nonneg hy hz)) (radius_nonneg p) (radius_nonneg _) ?_ ?_)
  · refine (radius_cost hb hu hh ht p).trans ?_
    exact (mul_le_mul_of_nonneg_left (radius_power hb hu p q) (by positivity)).trans_eq
      (by ring)
  · refine (radius_cost hb hu hh ht (third p q)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy) (by positivity)).trans_eq
      (by ring)

private lemma trilinear_pair {p q : Mode} (hp : 1 < radius p) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) (β h : ℝ) (a : Field) :
    trilinear β h a p q + trilinear β h a p (third p q) =
      rho h p * rho h q ^ 3 * rho h (third p q) ^ 3 *
        (‖a p‖ * ‖a q‖ * ‖a (third p q)‖) * (radius q ^ β + radius (third p q) ^ β) := by
  simp only [trilinear, third_twice, amp, ite_eq_left hp, ite_eq_left hq, ite_eq_left hr]
  have he : (rho h p ^ 2)⁻¹ * rho h p ^ 3 = rho h p := by
    rw [pow_succ (rho h p) 2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (rho_pos h p).ne'),
      one_mul]
  conv_rhs => lhs; lhs; lhs; lhs; rw [← he]
  ring

/-- Tail transfer for a smallest flat radius, with no ordering of the
Euclidean radii or of the other two flat radii. -/
theorem tail_kernel {β h : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4)
    (a : Field) (p q : Mode) (hp : 1 < radius p) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) (huq : rho h p ≤ rho h q)
    (hur : rho h p ≤ rho h (third p q)) :
    |triad h a p q| ≤ (2:ℝ)^12 * (alpha β h *
      (trilinear β h a p q + trilinear β h a p (third p q))) := by
  have hc := coefficient_bound hb hu hh ht hp hq hr huq hur
  have ht0 : 0 ≤ trilinear β h a p q + trilinear β h a p (third p q) := by
    rw [trilinear_pair hp hq hr]
    have := rho_pos h p
    have := rho_pos h q
    have := rho_pos h (third p q)
    have := radius_nonneg q
    have := radius_nonneg (third p q)
    positivity
  rw [triad, ← mul_assoc, abs_mul]
  refine (mul_le_mul hc (phase_le a p q) (abs_nonneg _) ((abs_nonneg _).trans hc)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 2^12)
    (mul_nonneg (zero_le_one.trans (alpha_ge hu hh ht)) ht0))
  rw [trilinear_pair hp hq hr]
  ring

end DSQG.Shear
