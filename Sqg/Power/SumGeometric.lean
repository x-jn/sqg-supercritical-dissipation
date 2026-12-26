/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The geometric kernel between a cutoff index and a dyadic shell -/
@[expose] public section
noncomputable section
namespace DSQG.Power.Sum
open Endpoint (scale scale_ge scale_succ)

def kernel (δ : ℝ) (i j : ℕ) : ℝ := ((scale ((i-j)+(j-i))) ^ δ)⁻¹

def cost (δ : ℝ) : ℝ := 2 * (1 - ((2:ℝ)^δ)⁻¹)⁻¹

theorem kernel_pos (δ : ℝ) (i j : ℕ) : 0 < kernel δ i j :=
  inv_pos.mpr (Real.rpow_pos_of_pos (positive _) _)

theorem cost_pos {δ : ℝ} (h : 0 < δ) : 0 < cost δ := by
  have h₀ := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) h
  have h₁ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₀)
  unfold cost
  positivity

theorem kernel_comm (δ : ℝ) (i j : ℕ) : kernel δ i j = kernel δ j i := by
  rw [kernel,kernel,Nat.add_comm]

theorem kernel_pow (δ q : ℝ) (i j : ℕ) :
    kernel δ i j ^ q = kernel (δ*q) i j := by
  rw [kernel,kernel,Real.inv_rpow (Real.rpow_nonneg (positive _).le δ),Real.rpow_mul (positive _).le]

theorem kernel_double (δ : ℝ) (i j : ℕ) :
    kernel δ i j = kernel (δ/2) i j * kernel (δ/2) i j := by
  rw [← sq, ← Real.rpow_ofNat, kernel_pow, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem kernel_eq {i j : ℕ} (h : i ≤ j) (δ : ℝ) :
    kernel δ i j = (scale i)^δ / (scale j)^δ := by
  have hprod : scale (j-i) * scale i = scale j := by
    rw [scale,scale,scale,←pow_add,Nat.sub_add_cancel h]
  unfold kernel
  rw [Nat.sub_eq_zero_of_le h,zero_add, ← hprod,
    Real.mul_rpow (positive _).le (positive _).le]
  have hd := Real.rpow_pos_of_pos (positive i) δ
  exact (inv_eq_one_div _).trans (by rw [div_mul_eq_div_div_swap,div_self hd.ne'])

private lemma powers (δ : ℝ) (i j : ℕ) :
    kernel δ i j = ((2:ℝ)^δ)⁻¹ ^ ((i-j)+(j-i)) := by
  rw [kernel, scale, inv_pow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm _ δ]

theorem kernel_sum {δ : ℝ} (h : 0 < δ) (i : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, kernel δ i j ≤ cost δ := by
  let r := ((2:ℝ)^δ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) h)
  have aux (u : Finset ℕ) (f : ℕ → ℕ) (hinj : Set.InjOn f u) :
      ∑ j ∈ u, r ^ f j ≤ (1-r)⁻¹ := by
    have hs := (summable_geometric_of_lt_one hr hl).sum_le_tsum (u.image f)
      (fun _ _ => pow_nonneg hr _)
    rw [Finset.sum_image hinj, tsum_geometric_of_lt_one hr hl] at hs
    exact hs
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j ≤ i),cost,two_mul]
  apply add_le_add
  · refine le_trans (b := ∑ j ∈ s.filter (fun j => j ≤ i), r^(i-j)) ?_ (aux _ _ ?_)
    · refine Finset.sum_le_sum (fun j hj => le_of_eq ?_)
      rw [powers, Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hj).2, add_zero]
    intro j hj k hk hjk
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hk).2
    change i-j = i-k at hjk
    omega
  · refine le_trans (b := ∑ j ∈ s.filter (fun j => ¬ j ≤ i), r^(j-i)) ?_ (aux _ _ ?_)
    · refine Finset.sum_le_sum (fun j hj => le_of_eq ?_)
      have hle := le_of_not_ge (Finset.mem_filter.mp hj).2
      rw [powers, Nat.sub_eq_zero_of_le hle, zero_add]
    intro j hj k hk hjk
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hk).2
    change j-i = k-i at hjk
    omega

variable {β : ℝ}

private theorem scale_upper (hb : 0 < β) (hu : β ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    {i : ℕ} (hi : r < scale (i+1)) :
    r ^ β ≤ 2 * (scale i) ^ β := by
  refine (Real.rpow_le_rpow hr hi.le hb.le).trans ?_
  rw [scale_succ, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (positive _).le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (positive i).le β)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu).trans_eq (Real.rpow_one _)

/-- Each mode contributes an exponentially decreasing kernel in the
distance between its shell and the observed cutoff. -/
theorem shell_weight (hb : 0 < β) (hu : β ≤ 1) (j : ℕ) {k : Mode} (hk : k ≠ 0) :
    w β (scale j) k / (scale j)^β ≤
      2 * kernel β (Floor.Weighted.band k) j * radius k ^ (4-2*β) := by
  obtain ⟨hi,hi'⟩ := Floor.Weighted.band_spec hk
  let i := Floor.Weighted.band k
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hn := positive j
  have hr' := Real.rpow_pos_of_pos hr β
  have hn' := Real.rpow_pos_of_pos hn β
  have hi'' := Real.rpow_pos_of_pos (positive i) β
  have hcrit := Real.rpow_nonneg hr.le (4-2*β)
  rcases le_total i j with h | h
  · rw [kernel_eq h, ← mul_div_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    calc
      _ ≤ radius k ^ (4-β) := Real.rpow_le_rpow
        (le_min hr.le hn.le) (min_le_left _ _) (by linarith)
      _ = radius k ^ β * radius k ^ (4-2*β) := by
        rw [← Real.rpow_add hr,show β+(4-2*β)=4-β by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (scale_upper hb hu hr.le hi') hcrit
  · have hle : scale j ≤ radius k :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hi
    have hcross : (scale j)^(4-2*β) * (scale i)^β ≤
        (scale j)^β * (radius k)^(4-2*β) := by
      rw [show 4-2*β = β+(4-3*β) by ring, Real.rpow_add hn,Real.rpow_add hr,
        mul_assoc, mul_comm (radius k ^ β)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.rpow_le_rpow hn.le hle (by linarith))
          (Real.rpow_le_rpow (positive i).le hi hb.le) hi''.le
          (Real.rpow_nonneg hr.le _)) hn'.le
    rw [w,min_eq_right hle,show 4-β = β+(4-2*β) by ring, Real.rpow_add hn,
      mul_div_cancel_left₀ _ hn'.ne',kernel_comm,kernel_eq h,← mul_div_assoc, div_mul_eq_mul_div]
    rw [le_div_iff₀ hi'']
    exact hcross.trans (by linarith only [mul_nonneg hn'.le hcrit])

end DSQG.Power.Sum
