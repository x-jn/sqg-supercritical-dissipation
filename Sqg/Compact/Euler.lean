/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Euler certificates for flows in a bounded ball

A one-sided enclosure uses a Lipschitz estimate on the radius-R ball and
a unit margin for the exact solution. The reported error is a finite
expression. The exponential majorant appears only in the proof that
arbitrarily fine successful tests exist for a strict target.
-/

@[expose] public section
noncomputable section

open Set

namespace DSQG.FiniteTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : E → E} {u : ℝ → E} {L R t : ℝ} {N i : ℕ}

/-- The fixed-step forward Euler method. -/
def iterate (V : E → E) (h : ℝ) (x : E) : ℕ → E
  | 0 => x
  | i+1 => iterate V h x i + h • V (iterate V h x i)

theorem continuous_iterate (hV : Continuous V) (i : ℕ) :
    Continuous (fun p : ℝ × E => iterate V p.1 p.2 i) := by
  induction i with
  | zero => exact continuous_snd
  | succ i ih => exact ih.add (continuous_fst.smul (hV.comp ih))

/-- Error cap after i steps of length at most η. -/
def defect (L R η : ℝ) (i : ℕ) : ℝ :=
  ((1+η*L)^i - 1) * (η*(L*R))

theorem defect_nonneg {η : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (he : 0 ≤ η) (i : ℕ) :
    0 ≤ defect L R η i := by
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg he hl))))
    (by positivity)

theorem defect_mono {η : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (he : 0 ≤ η)
    (hi : i ≤ N) : defect L R η i ≤ defect L R η N := by
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg he hl)) hi) _) (by positivity)

theorem defect_step (L R η : ℝ) (i : ℕ) :
    defect L R η (i+1) =
      L * (L*R*η + defect L R η i) * η + defect L R η i := by
  unfold defect
  rw [pow_succ]
  ring

/-- Every positive tolerance is achieved by some finite mesh size. -/
theorem defect_small (hl : 0 ≤ L) (hr : 0 ≤ R) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ defect L R (1/N) N < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp L * (L*R) / ε)
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨N, by exact_mod_cast hn, ?_⟩
  have hpow : (1+1/(N : ℝ)*L)^N ≤ Real.exp L := by
    apply (pow_le_pow_left₀ (by positivity)
      (show 1+1/(N : ℝ)*L ≤ Real.exp (1/(N : ℝ)*L) by
        rw [add_comm]; exact Real.add_one_le_exp _) N).trans
    rw [← Real.exp_natCast_mul, ← mul_assoc, mul_one_div_cancel hn.ne', one_mul]
  calc
    _ ≤ Real.exp L * (1/N*(L*R)) :=
      mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans hpow) (by positivity)
    _ = (Real.exp L * (L*R))/N := by ring
    _ < ε := (div_lt_iff₀ hn).mpr (by simpa only [mul_comm ε] using (div_lt_iff₀ he).mp hN)

private theorem error_step
    (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hV : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖V x - V y‖ ≤ L*‖x-y‖)
    (h0 : V 0 = 0)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (V (u r)) (Icc 0 1) r)
    (hu : ∀ r ∈ Icc (0 : ℝ) 1, ‖u r‖ + 1 ≤ R)
    {x : E} {s h η : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hsh : s+h ≤ 1) (hhη : h ≤ η)
    (hx : ‖u s - x‖ ≤ defect L R η i) (he : defect L R η i ≤ 1) :
    ‖u (s+h) - (x + h • V x)‖ ≤ defect L R η (i+1) := by
  let I := Icc s (s+h)
  have hsI : s ∈ I := ⟨le_rfl, le_add_of_nonneg_right hh⟩
  have hI : I ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs hsh
  have hur (r) (h : r ∈ Icc (0 : ℝ) 1) : ‖u r‖ ≤ R :=
    (le_add_of_nonneg_right zero_le_one).trans (hu r h)
  have hxr : ‖x‖ ≤ R := by
    have h := norm_sub_norm_le x (u s)
    rw [norm_sub_rev] at h
    linarith only [h, hx, he, hu _ (hI hsI)]
  have hslope (r) (h : r ∈ Icc (0 : ℝ) 1) : ‖V (u r)‖ ≤ L*R := by
    have hb := hV (u r) 0 (hur r h) (by simpa using hr)
    rw [h0, sub_zero, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hur r h) hl)
  have dh (r) (h : r ∈ I) :
      HasDerivWithinAt (fun z => u z - z • V x) (V (u r)-V x) I r := by
    simpa only [id_eq, one_smul, Pi.sub_def] using
      ((hd r (hI h)).mono hI).sub ((hasDerivWithinAt_id r I).smul_const (V x))
  have bh (r) (h : r ∈ I) : ‖V (u r) - V x‖ ≤ L * (L*R*η + defect L R η i) := by
    have hmv := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hslope (hI hsI) (hI h)
    have hη : ‖r-s‖ ≤ η := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.1)]
      linarith only [h.2, hhη]
    refine (hV _ _ (hur r (hI h)) hxr).trans (mul_le_mul_of_nonneg_left ?_ hl)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (u s) _).trans (add_le_add
      (hmv.trans (mul_le_mul_of_nonneg_left hη (mul_nonneg hl hr))) hx)
  have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    dh bh hsI (right_mem_Icc.mpr hsI.2)
  have hw : u (s+h) - (x + h • V x) =
      (u (s+h) - (s+h) • V x - (u s - s • V x)) + (u s - x) := by
    rw [add_smul]
    abel
  rw [hw, defect_step]
  refine (norm_add_le _ _).trans (add_le_add (hm.trans ?_) hx)
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left hhη (mul_nonneg hl (add_nonneg
    (mul_nonneg (mul_nonneg hl hr) (hh.trans hhη)) (defect_nonneg hl hr (hh.trans hhη) i)))

/-- Error at the selected time in the closed unit interval. -/
theorem error_bound
    (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hV : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖V x - V y‖ ≤ L*‖x-y‖)
    (h0 : V 0 = 0)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (V (u r)) (Icc 0 1) r)
    (hu : ∀ r ∈ Icc (0 : ℝ) 1, ‖u r‖ + 1 ≤ R)
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : 0 < N) (he : defect L R (1/N) N ≤ 1) :
    ‖u t - iterate V (t/N) (u 0) N‖ ≤ defect L R (1/N) N := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  let h := t / N
  have hh : 0 ≤ h := div_nonneg ht.1 hn'.le
  have hη : h ≤ 1 / N := div_le_div_of_nonneg_right ht.2 hn'.le
  have hN : (N : ℝ) * h = t := by unfold h; field_simp
  have hi (j : ℕ) (hj : j ≤ N) :
      ‖u (j*h) - iterate V h (u 0) j‖ ≤ defect L R (1/N) j := by
    induction j with
    | zero => simp [iterate, defect]
    | succ j ih =>
      have hsh : (j : ℝ)*h + h ≤ 1 := by
        rw [← add_one_mul, ← Nat.cast_succ]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j+1 : ℕ) ≤ (N : ℝ)) hh).trans
          (hN.le.trans ht.2)
      rw [Nat.cast_succ, add_one_mul, iterate]
      have hj' := Nat.le_of_succ_le hj
      exact error_step hl hr hV h0 hd hu (by positivity) hh hsh hη (ih hj')
        ((defect_mono hl hr (hh.trans hη) hj').trans he)
  simpa only [hN] using hi N le_rfl

end DSQG.FiniteTest
