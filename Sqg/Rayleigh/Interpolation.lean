/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Difference

/-!
# Frequency splitting around a comparison field

Only the true solution needs a size estimate at order six. At order five,
a uniform bound on the reference field and the Hamiltonian distance suffice.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

open Set

variable {a b : Field} {f : History} {T x : ℝ}

theorem sob_bound (hf : UniformRapid f T) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, sob m (f t) ≤ B := by
  obtain ⟨b,hb,h⟩ := hf.energy_majorant (w:=fun k => weight m k ^ 2) (weight_square m)
  refine ⟨|∑' k, b k|, abs_nonneg _, ?_⟩
  intro t ht
  refine le_trans ?_ (le_abs_self _)
  exact ((hf.atTime ht).energy_series (w:=fun k => weight m k ^ 2) (weight_square m)).tsum_le_tsum
    (fun k => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h t ht k)) hb

theorem mass_bound (hf : UniformRapid f T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, mass (f t) ≤ B := by
  simpa only [sob, weight, pow_zero, one_pow, mass] using sob_bound hf 0

private theorem interp_term (ha : a 0 = 0) (hx : 0 < x) (k : Mode) :
    x^11 * (weight 5 k ^ 2 * ‖a k‖^2) ≤
      x^11 * (x^2 * (weight 6 k ^ 2 * ‖a k‖^2) + 2 * (weight 5 k ^ 2 * ‖b k‖^2)) +
        2 * ((radius k)⁻¹ * ‖(a-b) k‖^2) := by
  have hr := radius_nonneg k
  have h₁ : 0 ≤ 1 + radius k := by positivity
  rcases le_total 1 (x * (1 + radius k)) with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
      (by positivity)
    have hw : weight 5 k ≤ x * weight 6 k := by
      calc
        _ ≤ (x * (1 + radius k)) * weight 5 k :=
            le_mul_of_one_le_left (weight_nonneg _ _) h
        _ = _ := by unfold weight; ring
    rw [← mul_assoc, ← mul_pow x (weight 6 k)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nonneg _ _) hw _) (sq_nonneg _)
  · by_cases hz : k = 0
    · subst k
      simp [ha]
      positivity
    have hr' := zero_lt_one.trans_le (one_le_radius hz)
    have hw : x^11 * weight 5 k ^ 2 ≤ (radius k)⁻¹ := by
      rw [← one_div, le_div_iff₀ hr']
      calc
        _ ≤ x^11 * weight 5 k ^ 2 * (1 + radius k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
        _ = (x * (1 + radius k))^11 := by unfold weight; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) h
    have hd : ‖a k‖^2 ≤ 2 * (‖b k‖^2 + ‖(a-b) k‖^2) := by
      have hnorm : ‖a k‖ ≤ ‖b k‖ + ‖(a-b) k‖ := by
        simpa only [Pi.sub_apply, sub_add_cancel, add_comm ‖a k - b k‖] using norm_add_le ((a-b) k) (b k)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith only [hsq, sq_nonneg (‖b k‖ - ‖(a-b) k‖)]
    have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ x^11 * weight 5 k ^ 2 by positivity)
    have hw' := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖(a-b) k‖)
    have hhigh : 0 ≤ x^11 * (x^2 * (weight 6 k ^ 2 * ‖a k‖^2)) := by positivity
    linarith only [hd',hw',hhigh]

theorem interp (ha : Datum a) (hb : Datum b) (hx : 0 < x) :
    x^11 * sob 5 a ≤ x^11 * (x^2 * sob 6 a + 2 * sob 5 b) + 2 * ham (a-b) := by
  have hs {c : Field} (hc : Rapid c) (m : ℕ) :
      HasSum (fun k => weight m k ^ 2 * ‖c k‖^2) (sob m c) :=
    (hc.energy_series (w:=fun k => weight m k ^ 2) (weight_square m)).hasSum
  exact hasSum_le (interp_term ha.1.1 hx) ((hs ha.2 5).mul_left _)
    (((((hs ha.2 6).mul_left _).add ((hs hb.2 5).mul_left _)).mul_left _).add
      ((ham_sum (datum_sub ha hb).2).mul_left _))

theorem interp_small (ha : Datum a) (hb : Datum b) (hx : 0 < x) (hx' : x ≤ 1)
    (hh : ham (a-b) ≤ (x^6)^2) :
    sob 5 a ≤ x * sob 6 a + 2 * sob 5 b + 2 := by
  have hs : 0 ≤ sob 6 a :=
    tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h' : ham (a-b) ≤ x^11 := by
    refine hh.trans ?_
    rw [← pow_mul, show 6*2=11+1 by decide, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hx'
  have hk := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show x^2 ≤ x by nlinarith) hs)
    (show 0 ≤ x^11 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < x^11 by positivity)
  linarith only [interp ha hb hx, h', hk]

end DSQG.Rayleigh
