/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.WeightDefs

/-! # From the linear observation to the weighted square sum -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder
open Endpoint (scale scale_ge)
open Cascade.Wide (Z5 Z5_nonneg)

/-- The constant is the tail of the p-series with exponent q − 2,
starting at 16. The finite Cauchy–Schwarz estimate uses only the
nonnegativity of the individual truncated moments. -/
theorem pulse_sq {q : ℝ} (hq : 3 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (a : Field), pulse J a ^ 2 ≤ C * layered q J a := by
  let w (i : ℕ) := base i ^ (2-q)
  have hw (i : ℕ) : 0 < w i := Real.rpow_pos_of_pos (base_pos i) _
  have hs : Summable w := by
    have h := (summable_nat_add_iff 16).2
      (Real.summable_nat_rpow.mpr (show 2-q < -1 by linarith only [hq]))
    simpa only [w,base,Nat.cast_add,Nat.cast_ofNat] using h
  refine ⟨∑' i, w i, (hw 0).trans_le (hs.le_tsum 0 (fun i _ => (hw i).le)),?_⟩
  intro J a
  let g (i : ℕ) := base i ^ q * Z5 (scale (J-i)) a
  have hg (i : ℕ) : 0 ≤ g i :=
    mul_nonneg (Real.rpow_nonneg (base_pos _).le _) (Z5_nonneg (scale_ge _) _)
  have he (i : ℕ) : Real.sqrt (w i) * Real.sqrt (g i) =
      base i * Real.sqrt (Z5 (scale (J-i)) a) := by
    rw [← Real.sqrt_mul (hw i).le]
    unfold w g
    rw [← mul_assoc,← Real.rpow_add (base_pos i),sub_add_cancel,Real.rpow_ofNat,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (base_pos _).le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 0 J)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (g i))
  simp_rw [he,fun i => Real.sq_sqrt (hw i).le,fun i => Real.sq_sqrt (hg i)] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => (hw i).le))
    (Finset.sum_nonneg (fun i _ => hg i)))

end DSQG.Adaptive
