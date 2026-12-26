/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Series
public import Sqg.Shear.Sym
public import Sqg.Shear.UnitKernel
public import Sqg.Shear.TailKernel

/-! # Selection of the shortest weighted frequency and the shear transfer bound -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

variable {β h A Y : ℝ} {a : Field}

/-- Priority goes to the unit shell. The other modes are ordered by the flat weight. -/
private def sortKey (h : ℝ) (p : Mode) : ℝ :=
  if 1 < radius p then rho h p else 0

private lemma sortKey_tail {p q : Mode} (hp : 1 < radius p)
    (hq : sortKey h p ≤ sortKey h q) : 1 < radius q ∧ rho h p ≤ rho h q := by
  rw [sortKey,ite_eq_left hp,sortKey] at hq
  split at hq
  · exact ⟨by assumption,hq⟩
  · exact ((rho_pos h p).not_ge hq).elim

private lemma selected (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hm : mass a ≤ A^2) (hy : transverse a Y)
    (p q : Mode) (hq : sortKey h p ≤ sortKey h q)
    (hr : sortKey h p ≤ sortKey h (third p q)) :
    |triad h a p q| ≤ (2:ℝ)^12 * major β h A Y a p q := by
  have hd := zero_le_one.trans (alpha_ge hu hh ht)
  by_cases hp : p = 0
  · rw [hp]
    refine le_trans ?_ (mul_nonneg (by norm_num) (major_nonneg β hh hA hY a 0 q))
    simp [triad,wedge]
  rcases (one_le_radius hp).eq_or_lt with h₁ | h₁
  · have h₀ := Rayleigh.mass_sum ha.2
    have hnorm : ‖a p‖ ≤ A := le_of_sq_le_sq
      ((h₀.summable.le_tsum p (fun _ _ => sq_nonneg _)).trans (h₀.tsum_eq.le.trans hm)) hA
    exact (unit_kernel hb hu hh ht hA hY a p q h₁.symm hnorm (hy p h₁.symm)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hd
        (add_nonneg (trilinear_nonneg _ _ _ _ _) (trilinear_nonneg _ _ _ _ _)))) (by norm_num))
  obtain ⟨hq',hq''⟩ := sortKey_tail h₁ hq
  obtain ⟨hr',hr''⟩ := sortKey_tail h₁ hr
  exact (tail_kernel hb hu hh ht a p q h₁ hq' hr' hq'' hr'').trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (lin_nonneg β hh hA hY) (linear_nonneg _ _ _ _ _))) (by norm_num))

private lemma third_cycle (p q : Mode) : third q (third p q) = p := by
  ext <;> simp [third]

private lemma third_back (p q : Mode) : third (third p q) p = q := by
  ext <;> simp [third]

private def cycle : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.2, third v.1 v.2)
  invFun v := (third v.1 v.2, v.1)
  left_inv := by rintro ⟨p,q⟩; simp only [third_cycle]
  right_inv := by rintro ⟨p,q⟩; simp only [third_back]

private lemma cycle_sum {g : Mode → Mode → ℝ} {s : ℝ}
    (h : HasSum (fun v : Mode × Mode => g v.1 v.2) s) :
    HasSum (fun v : Mode × Mode => g v.1 v.2 + g v.2 (third v.1 v.2) +
      g (third v.1 v.2) v.1) (s + s + s) :=
  (h.add (cycle.hasSum_iff.mpr h)).add (cycle.symm.hasSum_iff.mpr h)

private lemma two_choices {x y z : ℝ} :
    x ≤ y ∧ x ≤ z ∨ y ≤ z ∧ y ≤ x ∨ z ≤ x ∧ z ≤ y := by
  rcases le_total x y with h | h
  · rcases le_total x z with k | k
    · exact Or.inl ⟨h,k⟩
    · exact Or.inr (Or.inr ⟨k,k.trans h⟩)
  · rcases le_total y z with k | k
    · exact Or.inr (Or.inl ⟨k,h⟩)
    · exact Or.inr (Or.inr ⟨k.trans h,k⟩)

theorem major_bound (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hm : mass a ≤ A^2) (hy : transverse a Y)
    (p q : Mode) :
    triad h a p q ≤ (2:ℝ)^12 * (major β h A Y a p q +
      major β h A Y a q (third p q) + major β h A Y a (third p q) p) := by
  have hs := selected ha hb hu hh ht hA hY hm hy
  have hp := major_nonneg β hh hA hY a p q
  have hq := major_nonneg β hh hA hY a q (third p q)
  have hr := major_nonneg β hh hA hY a (third p q) p
  have hpow : 0 ≤ (2:ℝ)^12 := by norm_num
  refine (le_abs_self _).trans ?_
  rcases two_choices (x := sortKey h p) (y := sortKey h q) (z := sortKey h (third p q))
    with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (hs p q h₁ h₂).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right hq).trans (le_add_of_nonneg_right hr)) hpow)
  · have hv := hs q (third p q) h₁ (by rwa [third_cycle])
    rw [triad_cycle] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right hr)) hpow)
  · have hv := hs (third p q) p h₁ (by rwa [third_back])
    have he := (triad_cycle h a q (third p q)).trans (triad_cycle h a p q)
    rw [third_cycle] at he
    rw [he] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hp hq)) hpow)

private lemma compare_sums {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (h : HasSum f x) (k : HasSum g y) (hl : ∀ i, f i ≤ g i) : x ≤ y :=
  h.tsum_eq.symm.le.trans ((h.summable.tsum_le_tsum hl k.summable).trans k.tsum_eq.le)

theorem transfer_bound (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hm : mass a ≤ A^2) (hy : transverse a Y) :
    transfer h a ≤ (2:ℝ)^21 * cost β h A Y a * Z β h a := by
  obtain ⟨S,hs,hS⟩ := major_sum ha.2 hb hu hh ht hA hY
  have hh' := (cycle_sum (g := major β h A Y a) hs).mul_left ((2:ℝ)^12)
  have hb' := compare_sums (triad_sum ha hh ht) hh'
    (fun v => major_bound ha hb hu hh ht hA hY hm hy v.1 v.2)
  linarith only [hS,hb']

end DSQG.Shear
