/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs

/-!
# Adjacent fifth-order Hamiltonians on the reversed observation window

The weight for the difference at radii m and 2m is nonnegative. Its
two inverse-radius tails cancel exactly above 2m. The dissipative part
of the reversed derivative therefore costs only the rate at 2m.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder

open Set Cascade Cascade.Wide

namespace Difference

variable {m β ν : ℝ} {a : Field}

private lemma weight_nonneg (hm : 1 ≤ m) (k : Mode) :
    0 ≤ v5 m k - v5 (2*m) k / 32 := by
  have hp := zero_lt_one.trans_le hm
  have hmin : min (radius k) (2*m) ≤ 2 * min (radius k) m := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min (by linarith only [radius_nonneg k]) le_rfl
  have hw : w5 (2*m) k ≤ 32 * w5 m k := by
    refine (pow_le_pow_left₀ (le_min (radius_nonneg k) (zero_le_one.trans (twice_ge hm)))
      hmin 5).trans_eq ?_
    rw [mul_pow, w5]
    norm_num
  have hv : v5 (2*m) k ≤ 32 * v5 m k := by
    rw [v5, v5, ← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (by norm_num) (w5_nonneg hp.le k)) hw
      (hp.trans_le (le_max_right _ _)) (max_le_max_left _ (by linarith only [hp]))
  linarith only [hv]

private lemma weight_zero (hm : 1 ≤ m) {k : Mode} (hk : 2*m ≤ radius k) :
    v5 m k - v5 (2*m) k / 32 = 0 := by
  have h : m ≤ radius k := by linarith only [hm, hk]
  simp only [v5, w5, min_eq_right h, min_eq_right hk, max_eq_left h, max_eq_left hk]
  ring

lemma adjacent (ha : Rapid a) (hm : 1 ≤ m) : Z5 (2*m) a / 32 ≤ Z5 m a := by
  refine hasSum_le ?_ ((Z5_series ha (twice_ge hm)).hasSum.div_const 32)
    (Z5_series ha hm).hasSum
  intro k
  linarith only [mul_nonneg (weight_nonneg hm k) (sq_nonneg ‖a k‖)]

lemma loss (ha : Rapid a) (hm : 1 ≤ m) (hb : 0 < β) (hu : β ≤ 1) :
    G5 β m a - G5 β (2*m) a / 32 ≤
      (2*m)^β * (Z5 m a - Z5 (2*m) a / 32) := by
  have h2 := twice_ge hm
  refine hasSum_le ?_ ((G5_series ha hm hb hu).hasSum.sub
    ((G5_series ha h2 hb hu).hasSum.div_const 32))
    (((Z5_series ha hm).hasSum.sub ((Z5_series ha h2).hasSum.div_const 32)).mul_left _)
  intro k
  have h : radius k ^ β * (v5 m k - v5 (2*m) k / 32) ≤
      (2*m)^β * (v5 m k - v5 (2*m) k / 32) := by
    rcases le_total (radius k) (2*m) with hk | hk
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (radius_nonneg k) hk hb.le) (weight_nonneg hm k)
    · rw [weight_zero hm hk, mul_zero, mul_zero]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖a k‖)]

lemma grad_le (ha : Rapid a) {M : ℝ} (hm : m ≤ M) : grad m a ≤ grad M a := by
  refine hasSum_le ?_ (wide_low_series ha m).hasSum (wide_low_series ha M).hasSum
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold low
  by_cases h : radius k ≤ m
  · rw [ite_eq_left h, ite_eq_left (h.trans hm)]
  · rw [ite_eq_right h]
    split
    · exact radius_nonneg k
    · exact le_rfl

/-- Bound on the negative physical-time derivative, before normalization. -/
lemma reverse_slope (ha : Datum a) (hm : 1 ≤ m) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) :
    2 * (ν * G5 β m a - F (v5 m) a) -
        2 * (ν * G5 β (2*m) a - F (v5 (2*m)) a) / 32 ≤
      2 * ν * (2*m)^β * (Z5 m a - Z5 (2*m) a / 32) +
        1024 * grad (2*m) a * (Z5 m a + Z5 (2*m) a / 32) := by
  have hg := grad_le ha.2 (show m ≤ 2*m by linarith only [hm])
  have hl : |F (v5 m) a| ≤ 512 * grad (2*m) a * Z5 m a :=
    (wide_flux_bound hm (Or.inr rfl) ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by norm_num)) (Z5_nonneg hm a))
  have hr : |F (v5 (2*m)) a| ≤ 512 * grad (2*m) a * Z5 (2*m) a :=
    wide_flux_bound (twice_ge hm) (Or.inr rfl) ha
  linarith only [(abs_le.mp hl).1, (abs_le.mp hr).2,
    mul_le_mul_of_nonneg_left (loss ha.2 hm hb hu) hn.le]

end Difference

namespace Frame

variable (p : Frame)

theorem diff_nonneg {i : ℕ} (hi : i < p.J) {z : ℝ} (hz : z ∈ Icc 0 p.top) :
    0 ≤ p.diff i z := by
  have hd := Difference.adjacent (p.path_datum hz).2 (p.M_ge (i+1))
  rw [← p.M_step hi] at hd
  unfold diff h
  rw [sub_nonneg, div_right_comm]
  exact div_le_div_of_nonneg_right hd (sq_nonneg _)

private lemma h_reverse_deriv (i : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 p.top) :
    HasDerivAt (p.h i)
      (2 * (p.ν * G5 p.β (p.M i) (p.path z) - F (v5 (p.M i)) (p.path z)) / p.K^3) z := by
  have hs := p.hf.2.1 p.t ((half_pos p.hf.1).trans_le p.ht.1) p.ht.2
  have ht : p.time z ∈ Ioo 0 p.t :=
    ⟨(p.time_mem (Ioo_subset_Icc_self hz)).1, sub_lt_self _ (div_pos hz.1 p.K_pos)⟩
  have hc : HasDerivAt p.time (-(1 / p.K)) z :=
    ((hasDerivAt_id' z).div_const p.K).const_sub p.t
  have hd : HasDerivAt (p.h i)
      ((2 * (F (v5 (p.M i)) (p.path z) - p.ν * G5 p.β (p.M i) (p.path z)) *
        -(1 / p.K)) / p.K^2) z :=
    ((Z5_deriv hs p.hb p.hu (p.M_ge i) ht).comp z hc).div_const _
  convert hd using 1
  ring

/-- The estimate is along the given forward smooth solution. Only the
observation clock is reversed. -/
theorem diff_deriv {i : ℕ} (hi : i < p.J) {z : ℝ} (hz : z ∈ Ioo 0 p.top) :
    ∃ d, HasDerivAt (p.diff i) d z ∧
      d ≤ 2 * ((p.M i)^p.β / p.N^p.β) * p.diff i z +
        p.rate i z * (p.h (i+1) z + p.h i z / 32) := by
  refine ⟨_, (p.h_reverse_deriv (i+1) hz).sub ((p.h_reverse_deriv i hz).div_const 32), ?_⟩
  have hd := Difference.reverse_slope (p.path_datum (Ioo_subset_Icc_self hz))
    (p.M_ge (i+1)) p.hb p.hu p.hn
  rw [← p.M_step hi] at hd
  have hr : 2 * ((p.M i)^p.β / p.N^p.β) = 2 * p.ν * (p.M i)^p.β / p.K := by
    rw [K, show 2 * p.ν * (p.M i)^p.β = p.ν * (2 * (p.M i)^p.β) by ring,
      mul_div_mul_left _ _ p.hn.ne', mul_div_assoc]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hd
    (pow_nonneg p.K_pos.le 3)).trans_eq ?_)
  · ring
  · rw [hr]
    unfold diff rate h
    ring

end Frame
end DSQG.Ladder
