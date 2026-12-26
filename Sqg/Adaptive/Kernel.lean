/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.WeightDefs

/-!
# A single logarithmic Fourier kernel for the entire cutoff sum

For each nonzero mode choose the last cutoff above its capped radius.
At larger cutoffs the denominator in the Hamiltonian gives geometric
decay. At smaller cutoffs the fifth power in its numerator absorbs
both the growth of the index weight and a geometric decay factor.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder
open Endpoint (scale scale_ge scale_succ)
open Cascade.Wide (v5 w5 v5_nonneg)
open Power.Sum (kernel kernel_sum positive)

private theorem choose_index (J : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ j ≤ J, min r (scale J) ≤ scale (J-j) ∧
      scale (J-j) ≤ 2 * min r (scale J) ∧ (j = 0 ∨ r ≤ scale (J-j)) := by
  rcases le_total r (scale J) with h | h
  · rw [min_eq_left h]
    let s := (Finset.Icc 0 J).filter (fun j => r ≤ scale (J-j))
    have hs : s.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by simpa using h⟩⟩
    let j := s.max' hs
    have hj : j ∈ s := Finset.max'_mem _ _
    obtain ⟨hj', hrj⟩ := Finset.mem_filter.mp hj
    have hjJ := (Finset.mem_Icc.mp hj').2
    refine ⟨j, hjJ, hrj, ?_, Or.inr hrj⟩
    rcases hjJ.eq_or_lt with hj0 | hj1
    · rw [hj0, Nat.sub_self, scale, pow_zero]
      linarith
    have hl : scale (J-(j+1)) < r := by
      by_contra! hh
      have hm : j+1 ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj1⟩, hh⟩
      exact (Nat.not_succ_le_self j) (Finset.le_max' s _ hm)
    rw [show J-j = J-(j+1)+1 by omega, scale_succ]
    exact mul_le_mul_of_nonneg_left hl.le (by norm_num)
  · rw [min_eq_right h]
    refine ⟨0, Nat.zero_le _, ?_, ?_, Or.inl rfl⟩
    · simp
    · rw [Nat.sub_zero]
      linarith only [scale_ge J]

private theorem log_index {j J : ℕ} (hj : j ≤ J) {r : ℝ} (hr : 0 < r)
    (hl : r ≤ scale (J-j)) :
    base j ≤ 16 + 2 * (Real.log (scale J) - Real.log r) := by
  have ht : (1:ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
    linarith only [h]
  have hx := Real.log_le_log hr hl
  rw [scale, Real.log_pow, Nat.cast_sub hj] at hx
  rw [base, scale, Real.log_pow]
  linarith only [hx, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) j)]

private theorem weight_step {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 4) (i : ℕ) :
    (base (i+1))^q ≤ 2 * (base i)^q := by
  have hr : base (i+1) ≤ 17/16 * base i := by
    rw [base_succ]
    linarith only [base_ge i]
  have hs : ((17/16:ℝ))^q ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 17/16) hu).trans ?_
    rw [Real.rpow_ofNat]
    norm_num
  refine (Real.rpow_le_rpow (base_pos _).le hr hq).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 17/16) (base_pos _).le]
  exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (base_pos _).le _)

private theorem weight_growth {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 4) {i j : ℕ} (h : j ≤ i) :
    (base i)^q ≤ scale (i-j) * (base j)^q := by
  induction i, h using Nat.le_induction with
  | base => simp [scale]
  | succ i hi ih =>
    rw [show i + 1 - j = i - j + 1 by omega, scale_succ, mul_assoc]
    exact (weight_step hq hu i).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem scale_product {i j J : ℕ} (hi : i ≤ j) (hj : j ≤ J) :
    scale (j-i) * scale (J-j) = scale (J-i) := by
  rw [scale, scale, scale, ← pow_add, show j - i + (J-j) = J-i by omega]

private theorem early {q A : ℝ} (hq : 0 ≤ q) {i j J : ℕ} (hij : i ≤ j) (hj : j ≤ J)
    {k : Mode} (hr : 0 < radius k) (hrj : radius k ≤ scale (J-j)) (ha : base j ≤ A) :
    (base i)^q * v5 (scale (J-i)) k ≤
      kernel 1 j i * (32 * (A^q * (radius k)^5 / radius k)) := by
  have hA := (base_pos j).trans_le ha
  have ht := positive (J-i)
  have hs := positive (j-i)
  have hm : base i ≤ base j := by
    unfold base
    exact add_le_add (Nat.cast_le.mpr hij) le_rfl
  have hb := Real.rpow_le_rpow (base_pos _).le (hm.trans ha) hq
  have hx : scale (j-i) * radius k ≤ max (radius k) (scale (J-i)) :=
    (mul_le_mul_of_nonneg_left hrj hs.le).trans
      ((scale_product hij hj).le.trans (le_max_right _ _))
  have hv : v5 (scale (J-i)) k * scale (j-i) ≤ (radius k)^5 / radius k := by
    rw [v5, w5, div_mul_eq_mul_div, div_le_div_iff₀
      (hr.trans_le (le_max_left _ _)) hr, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (le_min hr.le ht.le) (min_le_left _ _) 5)
      hx (mul_nonneg hs.le hr.le) (pow_nonneg hr.le _)
  rw [kernel, Nat.sub_eq_zero_of_le hij, add_zero, Real.rpow_one,
    inv_mul_eq_div, le_div_iff₀ hs, mul_assoc]
  have hz : 0 ≤ v5 (scale (J-i)) k * scale (j-i) := mul_nonneg (v5_nonneg ht.le _) hs.le
  refine (mul_le_mul hb hv hz (Real.rpow_nonneg hA.le _)).trans ?_
  rw [← mul_div_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem late {q A R : ℝ} (hq : 0 ≤ q) (hu : q ≤ 4) {i j J : ℕ}
    (hji : j ≤ i) (hi : i ≤ J) {k : Mode} (hr : 0 < radius k)
    (hrj : scale (J-j) ≤ 2 * R) (ha : base j ≤ A) :
    (base i)^q * v5 (scale (J-i)) k ≤
      kernel 1 j i * (32 * (A^q * R^5 / radius k)) := by
  have hA := (base_pos j).trans_le ha
  have ht := positive (J-i)
  have hs := positive (i-j)
  have hb : (base i)^q ≤ scale (i-j) * A^q :=
    (weight_growth hq hu hji).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (base_pos _).le ha hq) hs.le)
  have hv : v5 (scale (J-i)) k ≤ scale (J-i)^5 / radius k := by
    rw [v5, w5]
    refine (div_le_div_of_nonneg_left
      (pow_nonneg (le_min hr.le ht.le) _) hr (le_max_left _ _)).trans ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_min hr.le ht.le) (min_le_right _ _) 5) hr.le
  have hx : scale (i-j)^2 * scale (J-i)^5 ≤ (2*R)^5 := by
    calc
      _ ≤ scale (i-j)^5 * scale (J-i)^5 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (scale_ge _) (by decide)) (by positivity)
      _ = scale (J-j)^5 := by rw [← mul_pow, scale_product hji hi]
      _ ≤ _ := pow_le_pow_left₀ (positive _).le hrj _
  rw [kernel, Nat.sub_eq_zero_of_le hji, zero_add, Real.rpow_one,
    inv_mul_eq_div, le_div_iff₀ hs]
  calc
    _ ≤ (scale (i-j) * A^q) * (scale (J-i)^5 / radius k) * scale (i-j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hb hv (v5_nonneg ht.le _) (by positivity)) hs.le
    _ = A^q * (scale (i-j)^2 * scale (J-i)^5) / radius k := by ring
    _ ≤ A^q * (2*R)^5 / radius k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hr.le
    _ = _ := by ring

theorem kernel_bound {q : ℝ} (hq : 3 < q) (hu : q ≤ 4) (J : ℕ) (k : Mode) :
    lifted q J k ≤ 128 * logKernel q (scale J) k := by
  by_cases hk : k = 0
  · subst k
    have hz (i : ℕ) : v5 (scale (J-i)) 0 = 0 := by
      rw [v5, w5, radius_zero, min_eq_left (positive _).le, zero_pow (by decide : 5 ≠ 0), zero_div]
    simp [lifted, logKernel, hz]
  have hq' : 0 ≤ q := by linarith
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  let R := min (radius k) (scale J)
  let A := 16 + 2 * (Real.log (scale J) - Real.log R)
  have hR : 0 < R := lt_min hr (positive _)
  obtain ⟨j, hj, hl, hg, ho⟩ := choose_index J (one_le_radius hk)
  have ha : base j ≤ A := log_index hj hR hl
  have hA := (base_pos j).trans_le ha
  have hp (i : ℕ) (hi : i ≤ J) :
      (base i)^q * v5 (scale (J-i)) k ≤ kernel 1 j i * (32 * (A^q * R^5 / radius k)) := by
    rcases lt_or_ge i j with hij | hji
    · have hh : radius k ≤ scale (J-j) := ho.resolve_left (by omega)
      have he : R = radius k := min_eq_left (hh.trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le J j)))
      rw [he]
      exact early hq' hij.le hj hr hh ha
    exact late hq' hu hji hi hr hg ha
  have hs : ∑ i ∈ Finset.Icc 0 J, kernel 1 j i ≤ 4 :=
    (kernel_sum zero_lt_one j _).trans_eq (by norm_num [Power.Sum.cost])
  rw [lifted, logKernel, ite_eq_right hk]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 0 J, kernel 1 j i * (32 * (A^q * R^5 / radius k)) :=
      Finset.sum_le_sum (fun i hi => hp i (Finset.mem_Icc.mp hi).2)
    _ ≤ 4 * (32 * (A^q * R^5 / radius k)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by dsimp only [A,R]; ring

end DSQG.Adaptive
