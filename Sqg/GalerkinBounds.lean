/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Commutator
public import Sqg.GalerkinBounds.Growth

/-!
# Local bounds independent of the Galerkin cutoff

If ‖a‖₃ ≤ N with N > 0, every box approximation satisfies
‖f(t)‖₃² ≤ 3 N² up to a constant times 1/N. On that interval
all higher Sobolev norms obey linear growth inequalities with coefficients
independent of the box. These are local estimates for arbitrary size data.
-/

@[expose] public section
noncomputable section

namespace DSQG
open Set

namespace GalerkinBounds

/-- The lattice constant includes the zero frequency. -/
theorem latticeConstant_pos : 0 < latticeConstant := by
  have h := summable_inv_weight.le_tsum 0
    (fun k _ => inv_nonneg.mpr (weight_nonneg 4 k))
  exact lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans_le (one_le_weight 4 0))) h

/-- Constant in the differential inequality for the squared norm of order m. -/
def rate (m : ℕ) : ℝ := 4 * Commutator.coeff m * Real.sqrt latticeConstant

theorem rate_pos (m : ℕ) : 0 < rate m :=
  mul_pos (mul_pos (by norm_num) (Commutator.coeff_pos m)) (Real.sqrt_pos.mpr latticeConstant_pos)

/-- Time guaranteed by an upper bound N > 0 on the order-three norm. -/
def duration (N : ℝ) : ℝ := (4 * rate 3 * N)⁻¹

theorem duration_pos {N : ℝ} (hN : 0 < N) : 0 < duration N :=
  inv_pos.mpr (mul_pos (mul_pos (by norm_num) (rate_pos 3)) hN)

variable {β ν N S : ℝ} {a : Field} {f : History} {n : ℕ}

theorem differential (hg : Galerkin β ν a n f S) (hn : 0 ≤ ν)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => sob m (f s)) d (Icc 0 S) t ∧
      d ≤ rate m * Real.sqrt (sob 3 (f t)) * sob m (f t) := by
  obtain ⟨d, hd, hle⟩ := sob_deriv_le hg hn m t ht
  have hr : Rapid (f t) := (hg.support t ht) ▸ rapid_cut n (f t)
  have hc := (le_abs_self _).trans (sob_commutator_bound m hr (hg.reality t ht))
  have hgrad := gradient_le_three hr
  refine ⟨d, hd, hle.trans ?_⟩
  calc
    _ ≤ 2 * ((2 * Commutator.coeff m) *
        (∑' k, weight 1 k * ‖f t k‖) * sob m (f t)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ 2 * ((2 * Commutator.coeff m) *
        (Real.sqrt latticeConstant * Real.sqrt (sob 3 (f t))) * sob m (f t)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgrad
            (mul_nonneg (by norm_num) (Commutator.coeff_pos m).le))
          (sob_nonneg _ _)) (by norm_num)
    _ = _ := by unfold rate; ring

theorem low_bound (hg : Galerkin β ν a n f S) (hn : 0 ≤ ν) (hN : 0 < N)
    (hS : S ≤ duration N) (ha : Rapid a) (h0 : sob 3 a ≤ N^2)
    {t : ℝ} (ht : t ∈ Icc 0 S) : sob 3 (f t) ≤ 3 * N^2 := by
  apply short_time (E := fun s => sob 3 (f s)) (rate_pos 3) hN hS
    (fun _ _ => sob_nonneg _ _) _ (differential hg hn 3) ht
  rw [hg.initial]
  exact (sob_cut_le ha 3 n).trans h0

theorem high_bound (hg : Galerkin β ν a n f S) (hn : 0 ≤ ν) (hN : 0 < N)
    (hS : S ≤ duration N) (ha : Rapid a) (h0 : sob 3 a ≤ N^2)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    sob m (f t) ≤ sob m a * Real.exp (rate m * (2*N) * S) := by
  have h : ∀ s ∈ Icc 0 S, ∃ d, HasDerivWithinAt (fun r => sob m (f r)) d (Icc 0 S) s ∧
      d ≤ rate m * (2*N) * sob m (f s) := by
    intro s hs
    obtain ⟨d, hd, hle⟩ := differential hg hn m s hs
    have hx : Real.sqrt (sob 3 (f s)) ≤ 2*N := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, (low_bound hg hn hN hS ha h0 hs).trans ?_⟩
      nlinarith only [sq_nonneg N]
    refine ⟨d, hd, hle.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (rate_pos m).le) (sob_nonneg _ _)
  refine le_trans (gronwall (E := fun r => sob m (f r)) h ht) ?_
  rw [hg.initial]
  exact mul_le_mul (sob_cut_le ha m n)
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (rate_pos m).le (by positivity))))
    (Real.exp_pos _).le (sob_nonneg _ _)

/-- One majorant for the entire family of approximations on a common interval.
Only nonnegativity of the damping coefficient is used in this a priori estimate. -/
theorem uniform {F : ℕ → History} (hn : 0 ≤ ν) (hN : 0 < N) (hS : S ≤ duration N)
    (ha : Rapid a) (h0 : sob 3 a ≤ N^2) (hg : ∀ n, Galerkin β ν a n (F n) S)
    (m : ℕ) : ∃ b : Mode → ℝ, Summable b ∧
      ∀ n t, t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k := by
  let B := Real.sqrt (sob (m+4) a * Real.exp (rate (m+4) * (2*N) * S))
  refine ⟨fun k => (weight 4 k)⁻¹ * B, summable_inv_weight.mul_right B, ?_⟩
  intro n t ht k
  have hr : Rapid (F n t) := ((hg n).support t ht) ▸ rapid_cut n (F n t)
  refine le_trans (mode_le_sob hr m k) ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (high_bound (hg n) hn hN hS ha h0 (m+4) ht))
    (inv_nonneg.mpr (weight_nonneg _ _))

end GalerkinBounds

/-- Uniform time from an upper bound on the squared order-five norm.
No condition relates the size of the initial datum to β. -/
theorem galerkin_bounds {β ν : ℝ} (_hb : 0 < β) (_hu : β ≤ 1) (hn : 0 < ν) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ a : Field, Datum a → sob 5 a ≤ M → ∀ F : ℕ → History,
      (∀ n, Galerkin β ν a n (F n) S) → ∀ m : ℕ, ∃ b : Mode → ℝ, Summable b ∧
        ∀ n t, t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k := by
  let N := Real.sqrt (|M| + 1)
  have hN : 0 < N := Real.sqrt_pos.mpr (by positivity)
  refine ⟨GalerkinBounds.duration N, GalerkinBounds.duration_pos hN, ?_⟩
  intro a ha hM F hg
  have h0 : sob 5 a ≤ N^2 := by
    rw [show N^2 = |M| + 1 from Real.sq_sqrt (by positivity)]
    exact hM.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact GalerkinBounds.uniform hn.le hN le_rfl ha.2
    ((GalerkinBounds.sob_mono ha.2 (by decide : 3 ≤ 5)).trans h0) hg

end DSQG
