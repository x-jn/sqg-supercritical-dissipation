/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Basic

/-! # Transfers with a unit velocity input

For a horizontal input the flat part of the weight removes transfers
between modes whose two horizontal frequencies are below the cutoff.
The remaining difference pays one factor of h, and dissipation provides
a further factor of h^β. The transverse inputs are estimated separately.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

variable {β h A Y : ℝ} {p q : Mode}

private lemma power_compare (hb : 0 < β) (hu : β ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 2*y) : x^β ≤ 2 * y^β := by
  refine (Real.rpow_le_rpow hx hxy hb.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
      (Real.rpow_one _)) (Real.rpow_nonneg hy _)

private lemma sixth_diff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hle : v ≤ 2*u) :
    |v^6 - u^6| ≤ 192 * u^5 * |v-u| := by
  have hterm (j k : ℕ) (he : j+k = 5) : v^j * u^k ≤ (2*u)^5 := by
    refine (mul_le_mul (pow_le_pow_left₀ hv hle j)
      (pow_le_pow_left₀ hu (by linarith only [hu] : u ≤ 2*u) k)
      (pow_nonneg hu _) (by positivity)).trans_eq ?_
    rw [← pow_add,he]
  rw [show v^6 - u^6 = (v^5 + v^4*u + v^3*u^2 + v^2*u^3 + v*u^4 + u^5) * (v-u)
      by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ v^5 + v^4*u + v^3*u^2 +
        v^2*u^3 + v*u^4 + u^5)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [hterm 5 0 rfl,hterm 4 1 rfl,hterm 3 2 rfl,
    hterm 2 3 rfl,hterm 1 4 rfl,hterm 0 5 rfl]

private lemma paired {u v x y b c : ℝ} (hu : 0 ≤ u) (huv : u ≤ 2*v)
    (hx : 0 ≤ x) (hxy : x ≤ 2*y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    u^6 * x * b * c ≤ 8 * ((u^3*b)^2 * x + (v^3*c)^2 * y) := by
  have h : u^3*b * (v^3*c) * x ≤ (u^3*b)^2 * x + (v^3*c)^2 * y := by
    linarith only [mul_nonneg (sq_nonneg (u^3*b - v^3*c)) hx,
      mul_le_mul_of_nonneg_left hxy (sq_nonneg (v^3*c)),mul_nonneg (sq_nonneg (u^3*b)) hx]
  calc
    _ = u^3*b * (u^3*c) * x := by ring
    _ ≤ u^3*b * ((2*v)^3*c) * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv _) hc) (by positivity)) hx
    _ = 8 * (u^3*b * (v^3*c) * x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private lemma unit_zero (h : ℝ) (a : Field) (hp : radius p = 1)
    (hsmall : radius q ≤ 1 ∨ radius (third p q) ≤ 1) : triad h a p q = 0 := by
  by_cases hq : q = 0
  · simp [triad,wedge,hq]
  by_cases hr : third p q = 0
  · have he := third_twice p q
    rw [hr,third,add_zero] at he
    have hw : wedge p q = 0 := by
      rw [← he]
      simp [wedge]
      ring
    simp [triad,hw]
  rcases hsmall with hy | hz
  · simp [triad,coeff,w,gap,hp,le_antisymm hy (one_le_radius hq)]
  · simp [triad,coeff,w,gap,hp,le_antisymm hz (one_le_radius hr)]

private lemma unit_coeff_id (hp : radius p = 1) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) : coeff h p q (third p q) = gap q * gap (third p q) *
      (rho h (third p q)^6 - rho h q^6) := by
  simp [coeff,w,gap,hp,hq,hr]
  ring

private lemma unit_coeff (hp : radius p = 1) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) (hle : rho h (third p q) ≤ 2 * rho h q) :
    |coeff h p q (third p q)| ≤ 192 * rho h q ^ 5 * |rho h (third p q) - rho h q| := by
  have he := unit_coeff_id (h := h) hp hq hr
  have hg := mul_nonneg (gap_nonneg q) (gap_nonneg (third p q))
  have hl := (mul_le_of_le_one_right (gap_nonneg q) (gap_le (third p q))).trans (gap_le q)
  rw [he,abs_mul,abs_of_nonneg hg]
  exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans
    (sixth_diff (rho_pos _ _).le (rho_pos _ _).le hle)

private lemma flat_cost (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4)
    (hp : radius p = 1) (hx : p.2 = 0) (he : rho h (third p q) ≠ rho h q) :
    1 ≤ 2 * (h^β * radius q ^ β) := by
  have hcut : 1 ≤ 2 * (h * radius q) := by
    by_contra! hsmall
    have hr : radius (third p q) ≤ 1 + radius q := by
      rw [third,radius_neg,← hp]
      exact radius_add_le _ _
    have h1 : h * |(q.1:ℝ)| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (abs_fst_le_radius q) hh.le).trans (by linarith only [hsmall])
    have h2 : h * |((third p q).1:ℝ)| ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left ((abs_fst_le_radius _).trans hr) hh.le).trans ?_
      linarith only [ht,hsmall]
    have h3 : |((third p q).2:ℝ)| = |(q.2:ℝ)| := by simp [third,hx]
    exact he (by simp only [rho,← max_assoc,max_eq_left h1,max_eq_left h2,h3])
  have hc := power_compare hb hu zero_le_one (mul_nonneg hh.le (radius_nonneg q)) hcut
  rwa [Real.one_rpow,Real.mul_rpow hh.le (radius_nonneg _)] at hc

private lemma unit_factor (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h) (ht : h ≤ 1/4)
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (a : Field) (hp : radius p = 1)
    (ha : ‖a p‖ ≤ A) (hy : p.2 ≠ 0 → ‖a p‖ ≤ Y) (q : Mode) :
    |rho h (third p q) - rho h q| * |wedge p q| * ‖a p‖ ≤
      2 * rho h q * radius q ^ β * lin β h A Y := by
  have hρ := rho_pos h q
  have hyb := Real.rpow_nonneg (radius_nonneg q) β
  have hv := mul_nonneg hY (zero_le_one.trans (alpha_ge hu hh ht))
  have hhoriz : 0 ≤ A*h*h^β := by positivity
  by_cases hx : p.2 = 0
  · by_cases he : rho h (third p q) = rho h q
    · rw [he,sub_self,abs_zero,zero_mul,zero_mul]
      exact mul_nonneg (by positivity) (add_nonneg hhoriz hv)
    have hw : |wedge p q| ≤ rho h q := by
      have hf := abs_fst_le_radius p
      rw [hp] at hf
      rw [wedge,hx,Int.cast_zero,zero_mul,sub_zero,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans (snd_le_rho h q)
    calc
      _ ≤ h * rho h q * A := mul_le_mul
        (mul_le_mul (rho_step hh p q hp hx) hw (abs_nonneg _) hh.le) ha
        (norm_nonneg _) (by positivity)
      _ ≤ h * rho h q * A * (2 * (h^β * radius q ^ β)) :=
        le_mul_of_one_le_right (by positivity) (flat_cost hb hu hh ht hp hx he)
      _ = 2 * rho h q * radius q ^ β * (A*h*h^β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) (by positivity)
  · have hs := (rho_diff hh p q).trans_eq (rho_unit ht hp)
    have hw := abs_wedge_le p q
    rw [hp,one_mul] at hw
    calc
      _ ≤ radius q * Y := mul_le_mul
        ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hw) (hy hx)
        (norm_nonneg _) (radius_nonneg _)
      _ ≤ 2 * alpha β h * rho h q * radius q ^ β * Y :=
        mul_le_mul_of_nonneg_right (radius_cost hb hu hh ht q) hY
      _ = 2 * rho h q * radius q ^ β * (Y * alpha β h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hhoriz) (by positivity)

theorem unit_kernel {β h A Y : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h)
    (ht : h ≤ 1/4) (hA : 0 ≤ A) (hY : 0 ≤ Y) (a : Field) (p q : Mode)
    (hp : radius p = 1) (ha : ‖a p‖ ≤ A) (hy : p.2 ≠ 0 → ‖a p‖ ≤ Y) :
    |triad h a p q| ≤ (2:ℝ)^12 * (lin β h A Y * linear β h a p q) := by
  have hlin : 0 ≤ lin β h A Y := by
    unfold lin
    exact add_nonneg (by positivity) (mul_nonneg hY (zero_le_one.trans (alpha_ge hu hh ht)))
  have hL (k : Mode) : 0 ≤ loss β h a k :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg k) _)
  rw [linear,ite_eq_left hp]
  have hsum := add_nonneg (hL q) (hL (third p q))
  by_cases hs : radius q ≤ 1 ∨ radius (third p q) ≤ 1
  · rw [unit_zero h a hp hs,abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg hlin hsum)
  obtain ⟨hq,hr⟩ := not_or.mp hs
  have hd := abs_le.mp ((rho_diff hh p q).trans_eq (rho_unit ht hp))
  have hc := unit_coeff (h := h) hp (lt_of_not_ge hq) (lt_of_not_ge hr)
    (by linarith only [hd.2,one_le_rho h q])
  have hqz : radius q ≤ 2 * radius (third p q) := by
    have h0 := radius_add_le p (third p q)
    rw [← radius_neg (p + third p q)] at h0
    change radius (third p (third p q)) ≤ _ at h0
    rw [third_twice,hp] at h0
    linarith only [h0,lt_of_not_ge hr]
  have hρ := rho_pos h q
  have hpair : rho h q ^ 6 * radius q ^ β * ‖a q‖ * ‖a (third p q)‖ ≤
      8 * (loss β h a q + loss β h a (third p q)) := by
    simp only [loss,amp,ite_eq_left (lt_of_not_ge hq),ite_eq_left (lt_of_not_ge hr)]
    exact paired hρ.le (by linarith only [hd.1,one_le_rho h (third p q)])
      (Real.rpow_nonneg (radius_nonneg _) _)
      (power_compare hb hu (radius_nonneg _) (radius_nonneg _) hqz) (norm_nonneg _) (norm_nonneg _)
  rw [triad,abs_mul,abs_mul]
  calc
    _ ≤ (192 * rho h q ^ 5 * |rho h (third p q) - rho h q|) *
        (|wedge p q| * (‖a p‖ * ‖a q‖ * ‖a (third p q)‖)) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left (phase_le a p q) (abs_nonneg _))
        (by positivity) (by positivity)
    _ = (192 * rho h q ^ 5 * ‖a q‖ * ‖a (third p q)‖) *
        (|rho h (third p q) - rho h q| * |wedge p q| * ‖a p‖) := by ring
    _ ≤ (192 * rho h q ^ 5 * ‖a q‖ * ‖a (third p q)‖) *
        (2 * rho h q * radius q ^ β * lin β h A Y) :=
      mul_le_mul_of_nonneg_left (unit_factor hb hu hh ht hA hY a hp ha hy q) (by positivity)
    _ = 384 * lin β h A Y * (rho h q ^ 6 * radius q ^ β * ‖a q‖ * ‖a (third p q)‖) := by ring
    _ ≤ 384 * lin β h A Y * (8 * (loss β h a q + loss β h a (third p q))) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = 3072 * (lin β h A Y * (loss β h a q + loss β h a (third p q))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hlin hsum)

/-- Both powers of h in the unit estimate occur on individual triads.
Choose q = (n,1), h = 1/n and p a positive coordinate vector. The
comparison is uniform as the off-unit amplitudes decrease to zero. -/
theorem unit_kernel_lower {n : ℕ} (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h)
    (ht : h ≤ 1/4) (hn : h * (n:ℝ) = 1) (hp : p = (1,0) ∨ p = (0,1))
    (hq : q = ((n:ℤ),1)) (a : Field) {d : ℝ} (hd : 0 < d) (ap : a p = 1)
    (aq : a q = (d:ℂ)) (ar : a (third p q) = (d:ℂ)) :
    0 < linear β h a p q ∧
      lin β h 1 (if p.2 = 0 then 0 else 1) * linear β h a p q ≤
        (2:ℝ)^13 * |triad h a p q| := by
  have hn' : 4 ≤ (n:ℝ) := by
    linarith only [hn,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]
  have hunit : radius p = 1 := by rcases hp with rfl|rfl <;> norm_num [radius]
  have hhq : rho h q = 1 := by norm_num [rho,hq,hn]
  have hs : radius q ^ 2 = (n:ℝ)^2 + 1 := by norm_num [radius_sq,hq]
  have hy : (n:ℝ) ≤ radius q := le_of_sq_le_sq (by linarith only [hs]) (radius_nonneg _)
  have hy' : radius q ≤ (n:ℝ)+1 := le_of_sq_le_sq (by linarith only [hs,hn']) (by positivity)
  have hz : radius q ≤ 1 + radius (third p q) := by
    have h0 := radius_add_le p (third p q)
    rw [← radius_neg (p + third p q)] at h0
    change radius (third p (third p q)) ≤ _ at h0
    rwa [third_twice,hunit] at h0
  have hz' : radius (third p q) ≤ 2*(n:ℝ) := by
    rw [third,radius_neg]
    linarith only [hunit,radius_add_le p q,hn',hy']
  have hy₁ : 1 < radius q := by linarith only [hn',hy]
  have hz₁ : 1 < radius (third p q) := by linarith only [hn',hy,hz]
  let D := (rho h (third p q)-1) * |wedge p q|
  have hD : 0 ≤ D := mul_nonneg (sub_nonneg.mpr (one_le_rho _ _)) (abs_nonneg _)
  have hgeom : rho h (third p q) ≤ 2 ∧
      lin β h 1 (if p.2 = 0 then 0 else 1) ≤ 2 * h^β * D := by
    unfold D
    rcases hp with rfl|rfl
    · have ht' : h * (1 + (n:ℝ)) = 1+h := by linarith only [hn]
      have hpos : 1 ≤ 1+h := by linarith only [hh]
      have hv : rho h (third (1,0) q) = 1+h := by
        rw [third,rho_neg,hq]
        norm_num [rho,abs_of_nonneg (by positivity : 0 ≤ 1+(n:ℝ)),ht',
          max_eq_left hpos,max_eq_right hpos]
      rw [hv]
      refine ⟨by linarith only [ht],?_⟩
      norm_num [lin,wedge,hq]
      linarith only [mul_nonneg hh.le (Real.rpow_nonneg hh.le β)]
    · have hv : rho h (third (0,1) q) = 2 := by
        rw [third,rho_neg,hq]
        norm_num [rho,hn]
      have hal : alpha β h = h^β * (n:ℝ) := by
        rw [alpha,div_eq_iff hh.ne',mul_assoc,mul_comm _ h,hn,mul_one]
      rw [hv]
      refine ⟨le_rfl,?_⟩
      norm_num [lin,wedge,hq,hal]
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [ht,hn'] : h ≤ n)
        (Real.rpow_nonneg hh.le β)]
  have hdis (k : Mode) (hk : radius k ≤ 2*(n:ℝ)) : h^β * radius k^β ≤ 2 := by
    rw [← Real.mul_rpow hh.le (radius_nonneg _)]
    simpa only [Real.one_rpow,mul_one] using power_compare hb hu
      (mul_nonneg hh.le (radius_nonneg k)) zero_le_one
      (by linarith only [hn,mul_le_mul_of_nonneg_left hk hh.le])
  have hload : 0 < linear β h a p q ∧ h^β * linear β h a p q ≤ 130*d^2 := by
    have hyb := Real.rpow_pos_of_pos (zero_lt_one.trans hy₁) β
    have hzb := Real.rpow_pos_of_pos (zero_lt_one.trans hz₁) β
    have hv := rho_pos h (third p q)
    have he : linear β h a p q = (radius q ^ β + rho h (third p q)^6 *
        radius (third p q)^β) * d^2 := by
      simp only [linear,ite_eq_left hunit,loss,amp,ite_eq_left hy₁,ite_eq_left hz₁,hhq,aq,ar,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
      ring
    rw [he,← mul_assoc (h^β)]
    refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    have hr := mul_le_mul (pow_le_pow_left₀ hv.le hgeom.1 6) (hdis _ hz') (by positivity)
      (by norm_num)
    linarith only [hr,hdis q (by linarith only [hy',hn'])]
  have htri : D*d^2 ≤ 16 * |triad h a p q| := by
    have he := unit_coeff_id (h := h) hunit hy₁ hz₁
    rw [hhq,one_pow] at he
    have hφ : Directed.phase a p q = d^2 := by
      rw [Directed.phase,ap,aq,ar,one_mul,← Complex.ofReal_mul,Complex.ofReal_re,sq]
    have hgg : 1 ≤ 16 * (gap q * gap (third p q)) := by
      linarith only [mul_le_mul (gap_lower hy₁) (gap_lower hz₁) zero_le_one
        (zero_le_one.trans (gap_lower hy₁))]
    have hv := one_le_rho h (third p q)
    have hv' : rho h (third p q) ≤ rho h (third p q)^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hv (by decide : 1 ≤ 6)
    have hc : rho h (third p q) - 1 ≤ 16 * |coeff h p q (third p q)| := by
      rw [he]
      calc
        _ ≤ rho h (third p q)^6 - 1 := by linarith only [hv']
        _ ≤ 16 * (gap q * gap (third p q)) * (rho h (third p q)^6 - 1) :=
          le_mul_of_one_le_left (sub_nonneg.mpr (hv.trans hv')) hgg
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    rw [triad,hφ,abs_mul,abs_mul,show |d^2| = d^2 from abs_of_nonneg (sq_nonneg d)]
    unfold D
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg (wedge p q)))
      (sq_nonneg d)).trans_eq (by ring)
  refine ⟨hload.1,(mul_le_mul_of_nonneg_right hgeom.2 hload.1.le).trans ?_⟩
  calc
    _ = 2 * (h^β * linear β h a p q) * D := by ring
    _ ≤ 2 * (130*d^2) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hload.2 (by norm_num)) hD
    _ ≤ _ := by linarith only [htri, abs_nonneg (triad h a p q)]

end DSQG.Shear
