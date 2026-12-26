/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Defs

/-! # Geometry of the flat weight and the off-unit energy -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

variable {h β : ℝ}

lemma one_le_rho (h : ℝ) (k : Mode) : 1 ≤ rho h k := le_max_left _ _

lemma rho_pos (h : ℝ) (k : Mode) : 0 < rho h k :=
  zero_lt_one.trans_le (one_le_rho _ _)

lemma fst_le_rho (h : ℝ) (k : Mode) : h * |(k.1 : ℝ)| ≤ rho h k :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma snd_le_rho (h : ℝ) (k : Mode) : |(k.2 : ℝ)| ≤ rho h k :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma rho_le (ht : h ≤ 1/4) (k : Mode) : rho h k ≤ 1 + radius k := by
  have hr := radius_nonneg k
  refine max_le (by linarith) (max_le ?_ ?_)
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : h ≤ 1)).trans
      ((abs_fst_le_radius _).trans (le_add_of_nonneg_left zero_le_one))
  · exact (abs_snd_le_radius _).trans (le_add_of_nonneg_left zero_le_one)

lemma rho_neg (h : ℝ) (k : Mode) : rho h (-k) = rho h k := by simp [rho]

lemma rho_add (hh : 0 < h) (p q : Mode) : rho h (p+q) ≤ rho h p + rho h q := by
  refine max_le ((one_le_rho h p).trans (le_add_of_nonneg_right (rho_pos h q).le))
    (max_le ?_ ?_)
  · simp only [Prod.fst_add, Int.cast_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le).trans ?_
    rw [mul_add]
    exact add_le_add (fst_le_rho _ _) (fst_le_rho _ _)
  · simp only [Prod.snd_add, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (snd_le_rho _ _) (snd_le_rho _ _))

lemma third_twice (p q : Mode) : third p (third p q) = q := by
  ext <;> simp [third]

lemma rho_diff (hh : 0 < h) (p q : Mode) : |rho h (third p q) - rho h q| ≤ rho h p := by
  have h₁ := rho_add hh (-p) (p+q)
  rw [neg_add_cancel_left, rho_neg] at h₁
  rw [third, rho_neg, abs_le]
  constructor <;> linarith only [h₁,rho_add hh p q]

private lemma horizontal (hh : 0 < h) (p q : Mode) (hp : radius p = 1) (hx : p.2 = 0) :
    rho h (third p q) ≤ h + rho h q := by
  rw [third,rho_neg]
  refine max_le ((one_le_rho _ _).trans (le_add_of_nonneg_left hh.le)) (max_le ?_ ?_)
  · simp only [Prod.fst_add, Int.cast_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_right hh.le ((abs_fst_le_radius p).trans_eq hp))
      (fst_le_rho _ _)
  · simp only [Prod.snd_add,hx,zero_add]
    exact (snd_le_rho h q).trans (le_add_of_nonneg_left hh.le)

lemma rho_step (hh : 0 < h) (p q : Mode) (hp : radius p = 1) (hx : p.2 = 0) :
    |rho h (third p q) - rho h q| ≤ h := by
  have hi := horizontal hh p (third p q) hp hx
  rw [third_twice] at hi
  rw [abs_le]
  constructor <;> linarith only [hi,horizontal hh p q hp hx]

lemma rho_unit (ht : h ≤ 1/4) {p : Mode} (hp : radius p = 1) : rho h p = 1 := by
  refine le_antisymm (max_le le_rfl (max_le ?_ ?_)) (one_le_rho _ _)
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : h ≤ 1)).trans
      ((abs_fst_le_radius p).trans_eq hp)
  · exact (abs_snd_le_radius p).trans_eq hp

lemma alpha_ge (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4) : 1 ≤ alpha β h := by
  rw [alpha,le_div_iff₀ hh,one_mul]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh (by linarith : h ≤ 1) hu

lemma h_mul_radius (hh : 0 < h) (ht : h ≤ 1/4) (k : Mode) :
    h * radius k ≤ 2 * rho h k := by
  have hr' : radius k ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq,add_sq,sq_abs,sq_abs]
    linarith only [mul_nonneg (abs_nonneg (k.1 : ℝ))
      (abs_nonneg (k.2 : ℝ))]
  have ht1 : h ≤ 1 := by linarith
  have h1 : h * radius k ≤ 2 * rho h k := by
    refine (mul_le_mul_of_nonneg_left hr' hh.le).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (fst_le_rho _ _)
      ((mul_le_of_le_one_left (abs_nonneg _) ht1).trans (snd_le_rho _ _))
  exact h1

lemma radius_cost (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4) (k : Mode) :
    radius k ≤ 2 * alpha β h * rho h k * radius k ^ β := by
  have hr := radius_nonneg k
  have hp := rho_pos h k
  have h1 := h_mul_radius hh ht k
  have hm : h * radius k ≤ (2 * rho h k) * (h * radius k) ^ β := by
    rcases lt_or_ge (h * radius k) 1 with h₁ | h₁
    · by_cases hz : h * radius k = 0
      · rw [hz,Real.zero_rpow hb.ne',mul_zero]
      have h' : 0 < h * radius k := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      have h₂ : h * radius k ≤ (h * radius k) ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h' h₁.le hu
      exact h₂.trans (le_mul_of_one_le_left (by positivity) (by linarith [one_le_rho h k]))
    · exact h1.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow h₁ hb.le))
  rw [Real.mul_rpow hh.le hr] at hm
  apply (mul_le_mul_iff_right₀ hh).mp
  refine hm.trans_eq ?_
  unfold alpha
  field_simp

lemma gap_nonneg (k : Mode) : 0 ≤ gap k := by
  unfold gap
  split
  · exact sub_nonneg.mpr (inv_radius_le _)
  · exact le_rfl

lemma gap_le (k : Mode) : gap k ≤ 1 := by
  unfold gap
  split
  · exact sub_le_self _ (inv_nonneg.mpr (radius_nonneg _))
  · exact zero_le_one

lemma gap_lower {k : Mode} (hk : 1 < radius k) : 1 ≤ 4 * gap k := by
  rw [gap, ite_eq_left hk]
  have h₁ : 1 < radius k ^ 2 := by nlinarith
  rw [radius_sq] at h₁
  have hi : (1 : ℤ) < k.1 ^ 2 + k.2 ^ 2 := by exact_mod_cast h₁
  have h₂ : 2 ≤ radius k ^ 2 := by
    rw [radius_sq]
    exact_mod_cast (show (2 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 by omega)
  have hr : 4/3 ≤ radius k :=
    le_of_sq_le_sq (by linarith only [h₂]) (radius_nonneg _)
  have he := inv_anti₀ (by norm_num : (0 : ℝ) < 4/3) hr
  norm_num at he
  linarith only [he]

lemma w_nonneg (h : ℝ) (k : Mode) : 0 ≤ w h k :=
  mul_nonneg (gap_nonneg _) (pow_nonneg (rho_pos _ _).le _)

lemma w_bound (_hh : 0 < h) (hu : h ≤ 1/4) (k : Mode) : |w h k| ≤ weight 6 k := by
  rw [abs_of_nonneg (w_nonneg _ _)]
  exact (mul_le_of_le_one_left (pow_nonneg (rho_pos _ _).le 6) (gap_le k)).trans
    (pow_le_pow_left₀ (rho_pos _ _).le (rho_le hu k) _)

lemma phase_le (a : Field) (p q : Mode) :
    |Directed.phase a p q| ≤ ‖a p‖ * ‖a q‖ * ‖a (third p q)‖ := by
  unfold Directed.phase
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_mul])

end DSQG.Shear
