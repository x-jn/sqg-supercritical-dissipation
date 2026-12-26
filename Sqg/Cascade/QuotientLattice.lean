/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientEnergy

/-!
# Scale-sensitive Fourier estimates for a frozen field

Only one frequency cutoff will be available. We estimate the first
absolute sum by splitting at an independent radius L. The lattice
estimates retain the power of L without a logarithmic loss.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Rayleigh

variable {a : Field} {L : ℝ}

def absSum (a : Field) : ℝ := ∑' k, ‖a k‖

def momentOne (a : Field) : ℝ := energy radius a

def momentThree (a : Field) : ℝ := energy (fun k => radius k ^ 3) a

theorem absSum_nn (a : Field) : 0 ≤ absSum a := tsum_nonneg (fun _ => norm_nonneg _)

theorem one_nn (a : Field) : 0 ≤ momentOne a :=
  tsum_nonneg fun k => mul_nonneg (radius_nonneg k) (sq_nonneg _)

theorem three_nn (a : Field) : 0 ≤ momentThree a :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (radius_nonneg k) 3) (sq_nonneg _)

theorem sum_one (ha : Rapid a) :
    HasSum (fun k => radius k * ‖a k‖^2) (momentOne a) := by
  refine (ha.energy_series (m:=1) (w:=radius) ?_).hasSum
  intro k
  rw [weight,pow_one,abs_of_nonneg (radius_nonneg _)]
  exact le_add_of_nonneg_left zero_le_one

theorem sum_three (ha : Rapid a) :
    HasSum (fun k => radius k ^ 3 * ‖a k‖^2) (momentThree a) := by
  refine (ha.energy_series (m:=3) (w:=fun k => radius k ^ 3) ?_).hasSum
  intro k
  rw [weight,abs_of_nonneg (pow_nonneg (radius_nonneg _) 3)]
  exact pow_le_pow_left₀ (radius_nonneg _) (le_add_of_nonneg_left zero_le_one) _

private theorem count (hL : 1 ≤ L) (s : Finset Mode) (hs : ∀ k ∈ s, radius k ≤ L) :
    (s.card:ℝ) ≤ 9*L^2 := by
  let n := ⌊L⌋
  let I := Finset.Icc (-n) n
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (zero_le_one.trans hL)
  have hi : (I.card:ℤ) = n+1 - -n := Int.card_Icc_of_le (-n) n (by omega)
  have hc : (I.card:ℝ) ≤ 3*L := by
    have h : (I.card:ℝ) = (n:ℝ)+1 - -(n:ℝ) := by exact_mod_cast hi
    have hn' : (n:ℝ) ≤ L := Int.floor_le _
    linarith only [h,hn',hL]
  have hm (z : ℤ) (hz : |(z:ℝ)| ≤ L) : z ∈ I := by
    have he : |z| ≤ n := Int.le_floor.mpr (by simpa using hz)
    exact Finset.mem_Icc.mpr (abs_le.mp he)
  have hi' : s ⊆ I ×ˢ I := fun k hk =>
    Finset.mem_product.mpr ⟨hm _ ((abs_fst_le_radius k).trans (hs k hk)),
      hm _ ((abs_snd_le_radius k).trans (hs k hk))⟩
  calc
    _ ≤ ((I ×ˢ I).card:ℝ) := by exact_mod_cast Finset.card_le_card hi'
    _ = (I.card:ℝ)^2 := by rw [Finset.card_product,Nat.cast_mul,sq]
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hc 2).trans_eq (by ring)

private theorem high_sum (hL : 1 ≤ L) (s : Finset Mode) (hs : ∀ k ∈ s, L < radius k) :
    ∑ k ∈ s, (radius k ^ 3)⁻¹ ≤ 72/L := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ k ∈ s, radius k) (by norm_num : (1:ℝ) < 2)
  have hh : ∀ k ∈ s, radius k ≤ 2^n * L := fun k hk =>
    (Finset.single_le_sum (fun j _ => radius_nonneg j) hk).trans
      (hn.le.trans (le_mul_of_one_le_right (by positivity) hL))
  clear hn
  induction n generalizing L s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem (fun k hk =>
      (hs k hk).not_ge (by simpa using hh k hk))
    rw [he, Finset.sum_empty]
    positivity
  | succ n ih =>
    have hL' := zero_lt_one.trans_le hL
    have h₂ : 1 ≤ 2*L := by linarith only [hL]
    let P := fun k => radius k ≤ 2*L
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    have hhi := ih h₂ (s.filter (fun k => ¬ P k))
      (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
      (fun k hk => (hh k (Finset.mem_filter.mp hk).1).trans_eq (by rw [pow_succ,mul_assoc]))
    have hlo : (∑ k ∈ s.filter P, (radius k ^ 3)⁻¹) ≤ 9*(2*L)^2 * (L^3)⁻¹ := by
      refine (Finset.sum_le_sum (fun k hk => inv_anti₀ (by positivity : 0 < L^3)
        (pow_le_pow_left₀ hL'.le (hs k (Finset.mem_filter.mp hk).1).le 3))).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count h₂ _ (fun k hk => (Finset.mem_filter.mp hk).2))
        (by positivity)
    exact (add_le_add hlo hhi).trans_eq (by field_simp; ring)

private theorem simple (x : ℝ) {u : ℝ} (hu : 0 < u) : x ≤ u⁻¹ + u*x^2 := by
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,mul_inv_cancel₀ hu.ne']
  linarith only [sq_nonneg (u*x - 1/2)]

theorem absSum_bound (ha : Rapid a) (hL : 1 ≤ L) :
    absSum a ≤ (81 + mass a)*L + (L^2)⁻¹ * momentThree a := by
  have hL' := zero_lt_one.trans_le hL
  refine ha.summable_norm.tsum_le_of_sum_le ?_
  intro s
  let P := fun k => radius k ≤ L
  have hm := (mass_sum ha).summable.sum_le_tsum (s.filter P) (fun _ _ => sq_nonneg _)
  have hy := (sum_three ha).summable.sum_le_tsum (s.filter (fun k => ¬P k))
    (fun k _ => mul_nonneg (pow_nonneg (radius_nonneg k) 3) (sq_nonneg _))
  rw [(mass_sum ha).tsum_eq] at hm
  rw [(sum_three ha).tsum_eq] at hy
  have hlo : ∑ k ∈ s.filter P, ‖a k‖ ≤ 9*L + L*mass a := by
    refine (Finset.sum_le_sum (fun k _ => simple ‖a k‖ hL')).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hm hL'.le)
    exact (mul_le_mul_of_nonneg_right
      (count hL _ (fun k hk => (Finset.mem_filter.mp hk).2)) (by positivity)).trans_eq
      (by field_simp)
  have hhi : ∑ k ∈ s.filter (fun k => ¬P k), ‖a k‖ ≤ 72*L + (L^2)⁻¹ * momentThree a := by
    have hh (k) (hk : k ∈ s.filter (fun k => ¬P k)) : L < radius k :=
      lt_of_not_ge (Finset.mem_filter.mp hk).2
    have hterm (k) (hk : k ∈ s.filter (fun k => ¬P k)) :
        ‖a k‖ ≤ L^2 * (radius k ^ 3)⁻¹ + (L^2)⁻¹ * (radius k ^ 3 * ‖a k‖^2) := by
      have hr := hL'.trans (hh k hk)
      simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_left_comm, mul_assoc] using
        simple ‖a k‖ (show 0 < radius k ^ 3 / L^2 by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
    exact (mul_le_mul_of_nonneg_left (high_sum hL _ hh) (by positivity)).trans_eq (by field_simp)
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  exact (add_le_add hlo hhi).trans_eq (by ring)

theorem one_bound (ha : Rapid a) (hL : 1 ≤ L) :
    momentOne a ≤ L * mass a + (L^2)⁻¹ * momentThree a := by
  have hL' := zero_lt_one.trans_le hL
  refine hasSum_le ?_ (sum_one ha) (((mass_sum ha).mul_left L).add
    ((sum_three ha).mul_left ((L^2)⁻¹)))
  intro k
  rw [← mul_assoc (L^2)⁻¹,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hr := radius_nonneg k
  rcases le_total (radius k) L with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left hL'.le)
    rw [le_inv_mul_iff₀ (by positivity : 0 < L^2), pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL'.le h 2) hr

end DSQG.Cascade.Quotient
