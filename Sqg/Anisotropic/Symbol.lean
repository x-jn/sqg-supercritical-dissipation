/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Basic

/-!
# The symmetrized SQG multiplier on a short-period grid

A fast input has nonzero second frequency. For two such inputs with slow
output the vertical squares cancel in the difference of squared radii.
Keeping the two transport multipliers together gives two inverse powers
of the grid spacing, which absorb the larger weight at the slow output.
-/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic

namespace Symbol

private def fast (u d : ℝ) := (d+u) * d^5
private def slow (ℓ d : ℝ) := (ℓ+d)^2 * d^4

section Weights
variable {ℓ u d e r c : ℝ}

private theorem fast_pos (hu : 0 < u) (hd : 0 < d) : 0 < fast u d :=
  mul_pos (add_pos hd hu) (pow_pos hd _)

private theorem fast_growth (hu : 0 < u) (hd : 0 < d) (he : 0 < e) (hr : 0 < r)
    (h : r ≤ d+e) : fast u r ≤ 64 * (fast u d + fast u e) := by
  have hx (x : ℝ) (hx : 0 < x) (hrx : r ≤ 2*x) : fast u r ≤ 64 * fast u x := by
    unfold fast
    refine (mul_le_mul (show r+u ≤ 2*(x+u) by linarith only [hrx,hu])
      (pow_le_pow_left₀ hr.le hrx 5) (pow_pos hr _).le (by positivity)).trans_eq ?_
    ring
  rcases le_total d e with hde | hed
  · linarith only [hx e he (by linarith only [h,hde]),fast_pos hu hd]
  · linarith only [hx d hd (by linarith only [h,hed]),fast_pos hu he]

private theorem fast_power (hu : 0 < u) (hd : 0 < d) : d^6 ≤ fast u d :=
  (show d^6 = d*d^5 by ring).le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu.le) (pow_pos hd _).le)

private theorem fast_lower (hu : 0 < u) (hd : 1 ≤ d) : u*d ≤ fast u d := by
  have hp := zero_lt_one.trans_le hd
  exact mul_le_mul (le_add_of_nonneg_left hp.le) (le_self_pow₀ hd (by decide : 5 ≠ 0))
    hp.le (add_pos hp hu).le

private theorem absorb (hℓ : 0 < ℓ) (hu : 0 < u) (hd : 1 ≤ d) :
    d ≤ (u⁻¹ + ℓ⁻¹) * fast u d :=
  ((le_inv_mul_iff₀ hu).mpr (fast_lower hu hd)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr hℓ.le))
      (fast_pos hu (zero_lt_one.trans_le hd)).le)

private theorem fast_pair {w : ℝ} (hℓ : 0 < ℓ) (hu : 0 < u) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 0 < r) (h : r ≤ d + e) (hc : 0 ≤ c) (hc' : c ≤ 4*d*e)
    (hw : w = fast u r ∨ w = slow ℓ r ∧ ℓ^2*c ≤ (d+e)^3) :
    w*c ≤ 2^20 * (u⁻¹ + ℓ⁻¹) * (d+e) * fast u d * fast u e := by
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  have hx := fast_pos hu hd'
  have hy := fast_pos hu he'
  have H : d*e*(fast u d + fast u e) ≤
      2 * (u⁻¹ + ℓ⁻¹) * (d+e) * fast u d * fast u e := by
    linarith only [
      mul_le_mul_of_nonneg_left (absorb hℓ hu he) (mul_pos (add_pos hd' he') hx).le,
      mul_le_mul_of_nonneg_left (absorb hℓ hu hd) (mul_pos (add_pos hd' he') hy).le,
      mul_nonneg (sq_nonneg e) hx.le,mul_nonneg (sq_nonneg d) hy.le]
  have H0 : 0 ≤ d*e*(fast u d + fast u e) := by positivity
  have H1 := mul_le_mul (fast_growth hu hd' he' hr h) hc' hc (by positivity)
  rcases hw with rfl | ⟨rfl,hcancel⟩
  · linarith only [H1,H,H0]
  have hde : d+e ≤ 2*d*e := by
    linarith only [le_mul_of_one_le_left he'.le hd,le_mul_of_one_le_right hd'.le he]
  have hpow := (fast_power hu (add_pos hd' he')).trans
    (fast_growth hu hd' he' (add_pos hd' he') le_rfl)
  have H2 := mul_le_mul hde hpow (pow_nonneg (add_pos hd' he').le 6) (by positivity)
  have H3 := mul_le_mul (pow_le_pow_left₀ hr.le h 4) hcancel
    (mul_nonneg (sq_nonneg ℓ) hc) (pow_nonneg (add_pos hd' he').le 4)
  have hs : slow ℓ r ≤ 2*r^4*ℓ^2 + 2*fast u r := by
    unfold slow
    have ha : (ℓ+r)^2 ≤ 2*ℓ^2 + 2*r^2 := by linarith only [sq_nonneg (ℓ-r)]
    linarith only [mul_le_mul_of_nonneg_right ha (pow_pos hr 4).le, fast_power hu hr]
  linarith only [mul_le_mul_of_nonneg_right hs hc,H1,H2,H3,H,H0]

private theorem mixed_pair (hℓ : 1 ≤ ℓ) (hu : 0 < u) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 0 < r) (h : r ≤ d + e) (hc : 0 ≤ c) (hc' : c ≤ ℓ*e+d) :
    fast u r * c ≤ 2^20 * (u⁻¹ + ℓ⁻¹) * (d+e) * slow ℓ d * fast u e := by
  have hl := zero_lt_one.trans_le hℓ
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  have hx := fast_pos hu hd'
  have hy := fast_pos hu he'
  have hs : ℓ^2 ≤ slow ℓ d :=
    (pow_le_pow_left₀ hl.le (le_add_of_nonneg_right hd'.le) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hd))
  have hs' : ℓ ≤ (u⁻¹ + ℓ⁻¹) * slow ℓ d :=
    ((le_inv_mul_iff₀ hl).mpr (show ℓ*ℓ ≤ slow ℓ d by rw [← sq]; exact hs)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (inv_nonneg.mpr hu.le))
        ((sq_nonneg ℓ).trans hs))
  have hE : fast u e * c ≤ (u⁻¹ + ℓ⁻¹) * (d+e) * slow ℓ d * fast u e := by
    have hc'' : c ≤ ℓ * (d+e) := by
      linarith only [hc',le_mul_of_one_le_left hd'.le hℓ]
    rw [mul_comm (fast u e)]
    exact mul_le_mul_of_nonneg_right
      (hc''.trans ((mul_le_mul_of_nonneg_right hs' (add_pos hd' he').le).trans_eq
        (by ring))) hy.le
  have hdu : (d+u)*e ≤ (ℓ+d) * ((u⁻¹ + ℓ⁻¹) * fast u e) := by
    have h₁ := (fast_lower hu he).trans_eq (mul_inv_cancel_left₀ hl.ne' (fast u e)).symm
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (inv_nonneg.mpr hu.le) : ℓ⁻¹ ≤ u⁻¹+ℓ⁻¹) hy.le) hl.le
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (absorb hl hu he) hd'.le]
  have hD : fast u d * c ≤ (u⁻¹ + ℓ⁻¹) * (d+e) * slow ℓ d * fast u e := by
    have hc'' : c ≤ (ℓ+d)*e := by
      linarith only [hc',le_mul_of_one_le_right hd'.le he]
    calc
      _ ≤ fast u d * ((ℓ+d)*e) := mul_le_mul_of_nonneg_left hc'' hx.le
      _ = (d+u)*e * d * ((ℓ+d)*d^4) := by unfold fast; ring
      _ ≤ (ℓ+d) * ((u⁻¹ + ℓ⁻¹) * fast u e) * (d+e) * ((ℓ+d)*d^4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hdu (le_add_of_nonneg_right he'.le) hd'.le
          (by positivity)) (by positivity)
      _ = _ := by unfold slow; ring
  linarith only [mul_le_mul_of_nonneg_right (fast_growth hu hd' he' hr h) hc,
    hE,hD,mul_nonneg hy.le hc]

end Weights

section Geometry
variable {L : ℕ} {u : ℝ} {p q : Mode}

private theorem wide (L : ℕ) (p : Mode) : 1 ≤ width L p :=
  (le_add_of_nonneg_right (abs_nonneg (p.1 : ℝ))).trans
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))

private theorem horizontal (L : ℕ) (p : Mode) : |(p.1 : ℝ)| ≤ width L p :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))

private theorem width_triangle (L : ℕ) (p q : Mode) :
    width L (p+q) ≤ width L p + width L q := by
  have hs := div_le_div_of_nonneg_right (abs_add_le (p.2 : ℝ) (q.2 : ℝ))
    (Nat.cast_nonneg (α:=ℝ) L)
  rw [add_div] at hs
  simp only [width,Prod.fst_add,Prod.snd_add,Int.cast_add]
  linarith only [hs,abs_add_le (p.1 : ℝ) (q.1 : ℝ)]

private theorem radius_width (hL : 1 ≤ (L:ℝ)) (p : Mode) : radius p ≤ L * width L p := by
  have hl := zero_lt_one.trans_le hL
  have hr : radius p ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [radius_sq,add_sq,sq_abs,sq_abs]
    linarith only [mul_nonneg (abs_nonneg (p.1 : ℝ)) (abs_nonneg (p.2 : ℝ))]
  unfold width
  rw [mul_add,mul_div_cancel₀ _ hl.ne']
  linarith only [hr,hl,le_mul_of_one_le_left (abs_nonneg (p.1 : ℝ)) hL]

private theorem flat_radius (L : ℕ) (hp : p.2 = 0) : radius p ≤ width L p := by
  simpa only [radius,hp,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    Real.sqrt_sq_eq_abs] using horizontal L p

private theorem grid_radius (hp : grid L p) (hv : p.2 ≠ 0) : (L:ℝ) ≤ radius p := by
  obtain ⟨j,hj⟩ := hp
  have hn : j ≠ 0 := fun h => hv (by simp [hj,h])
  refine le_trans ?_ (abs_snd_le_radius p)
  rw [hj,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hn)

private theorem one_fast (hL : 1 ≤ (L:ℝ)) (hp : (L:ℝ) ≤ radius p) (q : Mode) :
    |coupling p q| ≤ 2 * width L p * width L q := by
  have hd := zero_lt_one.trans_le (wide L p)
  have he := zero_lt_one.trans_le (wide L q)
  have hl := zero_lt_one.trans_le hL
  have h₁ := mul_le_mul (horizontal L p) ((abs_snd_le_radius q).trans (radius_width hL q))
    (abs_nonneg _) hd.le
  have h₂ := mul_le_mul ((abs_snd_le_radius p).trans (radius_width hL p)) (horizontal L q)
    (abs_nonneg _) (mul_pos hl hd).le
  rw [coupling,abs_div,abs_of_nonneg (radius_nonneg _),div_le_iff₀ (hl.trans_le hp),wedge]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hp (mul_pos hd he).le]

/-- For slow output, rationalizing the radius difference removes the
large second frequencies from its numerator. -/
private theorem cancellation (hl : 0 < (L:ℝ)) (hp : (L:ℝ) ≤ radius p)
    (hq : (L:ℝ) ≤ radius q) (hk : (p+q).2 = 0) :
    (L:ℝ)^2 * |coupling p q + coupling q p| ≤ (width L p + width L q)^3 := by
  have hr := hl.trans_le hp
  have hs := hl.trans_le hq
  have hd := zero_lt_one.trans_le (wide L p)
  have he := zero_lt_one.trans_le (wide L q)
  have hv : (q.2 : ℝ) = -(p.2 : ℝ) := by
    have h : (p.2 : ℝ) + (q.2 : ℝ) = 0 := by exact_mod_cast (show p.2 + q.2 = 0 from hk)
    linarith only [h]
  have hdiff : |radius q ^ 2 - radius p ^ 2| ≤ (width L p + width L q)^2 := by
    rw [radius_sq,radius_sq,hv,neg_sq,add_sub_add_right_eq_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    linarith only [sq_abs (p.1 : ℝ),sq_abs (q.1 : ℝ),mul_pos hd he,
      pow_le_pow_left₀ (abs_nonneg _) (horizontal L p) 2,
      pow_le_pow_left₀ (abs_nonneg _) (horizontal L q) 2]
  have hsymm : coupling q p * radius q = -(coupling p q * radius p) := by
    rw [coupling,coupling,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hr.ne']
    unfold wedge
    ring
  have hid : (coupling p q + coupling q p) * (radius q * (radius q + radius p)) =
      coupling p q * (radius q ^ 2 - radius p ^ 2) := by
    rw [← mul_assoc,add_mul,hsymm]
    ring
  have hcoupling : |coupling p q| ≤ width L p + width L q := by
    have heq : coupling p q = coupling p (p+q) := by
      simp only [coupling,wedge,Prod.fst_add,Prod.snd_add,Int.cast_add]
      ring
    rw [heq]
    exact (abs_coupling_le p (p+q)).trans ((flat_radius L hk).trans (width_triangle L p q))
  have hden : (L:ℝ)^2 ≤ radius q * (radius q + radius p) := by
    rw [sq]
    exact mul_le_mul hq (hq.trans (le_add_of_nonneg_right hr.le)) hl.le hs.le
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans ?_
  have heq := congrArg (abs : ℝ → ℝ) hid
  rw [abs_mul,abs_of_nonneg (mul_pos hs (add_pos hs hr)).le,abs_mul] at heq
  rw [heq]
  exact (mul_le_mul hcoupling hdiff (abs_nonneg _) (add_pos hd he).le).trans_eq (by ring)

private theorem mixed (hL : 1 ≤ (L:ℝ)) (hu : 0 < u) (hp : p.2 = 0) (hq : q.2 ≠ 0) :
    factor L u (p+q) * |coupling p q + coupling q p| ≤
      2^20 * (u⁻¹ + (L:ℝ)⁻¹) * (width L p + width L q) * factor L u p * factor L u q := by
  have hk : (p+q).2 ≠ 0 := by simp [hp,hq]
  rw [factor,ite_eq_right hk,factor,ite_eq_left hp,factor,ite_eq_right hq]
  exact mixed_pair hL hu (wide L p) (wide L q) (zero_lt_one.trans_le (wide L (p+q)))
    (width_triangle L p q) (abs_nonneg _) ((abs_add_le _ _).trans
      (add_le_add ((abs_coupling_le p q).trans (radius_width hL q))
        ((abs_coupling_le q p).trans (flat_radius L hp))))

end Geometry
end Symbol

open Symbol

/-- Symmetrized SQG multiplier bound on the grid of vertical spacing L.
The right side loses only one derivative measured in the rescaled width. -/
theorem symbol_bound {L : ℕ} {u : ℝ} (hL : 2 ≤ L) (hu : 1 ≤ u) (p q : Mode)
    (hp : grid L p) (hq : grid L q) :
    factor L u (p+q) * |coupling p q + coupling q p| ≤
      2^20 * (u⁻¹ + (L:ℝ)⁻¹) * (width L p + width L q) * factor L u p * factor L u q := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hl' := zero_lt_one.trans_le hl
  have hu' := zero_lt_one.trans_le hu
  by_cases h₁ : p.2 = 0
  · by_cases h₂ : q.2 = 0
    · have hzero : coupling p q + coupling q p = 0 := by simp [coupling,wedge,h₁,h₂]
      have hd := zero_lt_one.trans_le (wide L p)
      have he := zero_lt_one.trans_le (wide L q)
      rw [hzero,abs_zero,mul_zero,factor,ite_eq_left h₁,factor,ite_eq_left h₂]
      positivity
    exact mixed hl hu' h₁ h₂
  by_cases h₂ : q.2 = 0
  · have hm := mixed hl hu' h₂ h₁
    rw [add_comm q p,add_comm (coupling q p),add_comm (width L q)] at hm
    exact hm.trans_eq (by ring)
  have hr := grid_radius hp h₁
  have hs := grid_radius hq h₂
  have hc : |coupling p q + coupling q p| ≤ 4 * width L p * width L q := by
    refine (abs_add_le _ _).trans ?_
    linarith only [one_fast hl hr q,one_fast hl hs p]
  have hw₁ : factor L u p = fast u (width L p) := by simp only [factor,ite_eq_right h₁,fast]
  have hw₂ : factor L u q = fast u (width L q) := by simp only [factor,ite_eq_right h₂,fast]
  rw [hw₁,hw₂]
  refine fast_pair hl' hu' (wide L p) (wide L q) (zero_lt_one.trans_le (wide L (p+q)))
    (width_triangle L p q) (abs_nonneg _) hc ?_
  by_cases hk : (p+q).2 = 0
  · exact Or.inr ⟨by simp only [factor,ite_eq_left hk,slow],cancellation hl' hr hs hk⟩
  · exact Or.inl (by simp only [factor,ite_eq_right hk,fast])

end DSQG.Anisotropic
