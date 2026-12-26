/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

/-!
# Uniform Galerkin estimates for dissipative SQG

We work with the square of a Sobolev norm. All time derivatives here
are one-sided at the endpoints. The box cutoff is removed from a
pairing only after using support of the solution itself.
-/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinBounds

open Set

/-- The energy series converges for every rapidly decreasing sequence. -/
theorem sob_summable {a : Field} (ha : Rapid a) (m : ℕ) :
    Summable (fun k => (weight m k)^2 * ‖a k‖^2) := by
  have hs := ha.summable_weight m
  have hp : 0 ≤ (fun k => weight m k * ‖a k‖) :=
    fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _)
  have hi : Function.Injective (fun k : Mode => (k,k)) :=
    fun _ _ h => congrArg Prod.fst h
  simpa only [Function.comp_def, ← sq, mul_pow] using
    (hs.mul_of_nonneg hs hp hp).comp_injective hi

theorem sob_nonneg (m : ℕ) (a : Field) : 0 ≤ sob m a :=
  tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem sob_cut_le {a : Field} (ha : Rapid a) (m n : ℕ) :
    sob m (cut n a) ≤ sob m a := by
  apply Summable.tsum_le_tsum _ (sob_summable (rapid_cut n a) m) (sob_summable ha m)
  intro k
  by_cases hk : inBox n k
  · simp [cut, hk]
  · simp only [cut, hk, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Taking four extra powers yields a summable majorant for every order. -/
theorem mode_le_sob {a : Field} (ha : Rapid a) (m : ℕ) (k : Mode) :
    weight m k * ‖a k‖ ≤ (weight 4 k)⁻¹ * Real.sqrt (sob (m + 4) a) := by
  have hw : 0 < weight 4 k := zero_lt_one.trans_le (one_le_weight 4 k)
  rw [le_inv_mul_iff₀ hw]
  have he : weight 4 k * (weight m k * ‖a k‖) = weight (m + 4) k * ‖a k‖ := by
    rw [← mul_assoc, mul_comm (weight 4 k)]
    simp only [weight, pow_add]
  rw [he]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow]
  exact (sob_summable ha (m + 4)).le_tsum k
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

def latticeConstant : ℝ := ∑' k : Mode, (weight 4 k)⁻¹

theorem latticeConstant_nonneg : 0 ≤ latticeConstant :=
  tsum_nonneg (fun k => inv_nonneg.mpr (weight_nonneg _ k))

open Filter Topology

theorem gradient_le_three {a : Field} (ha : Rapid a) :
    (∑' k, weight 1 k * ‖a k‖) ≤ Real.sqrt latticeConstant * Real.sqrt (sob 3 a) := by
  rw [← Real.sqrt_mul latticeConstant_nonneg]
  apply Real.le_sqrt_of_sq_le
  have hsum : Tendsto (fun s : Finset Mode => ∑ k ∈ s, weight 1 k * ‖a k‖)
      atTop (𝓝 (∑' k, weight 1 k * ‖a k‖)) := (ha.summable_weight 1).hasSum
  refine le_of_tendsto (hsum.pow 2) (Eventually.of_forall (fun s => ?_))
  have hid (k : Mode) :
      (weight 2 k)⁻¹ * (weight 3 k * ‖a k‖) = weight 1 k * ‖a k‖ := by
    have hw : weight 3 k = weight 2 k * weight 1 k := by unfold weight; ring
    rw [hw, mul_assoc (weight 2 k), inv_mul_cancel_left₀]
    exact (zero_lt_one.trans_le (one_le_weight 2 k)).ne'
  have hu : (∑ k ∈ s, ((weight 2 k)⁻¹)^2) ≤ latticeConstant := by
    have hsq (k : Mode) : ((weight 2 k)⁻¹)^2 = (weight 4 k)⁻¹ := by
      rw [inv_pow]; unfold weight; ring
    simp_rw [hsq]
    exact summable_inv_weight.sum_le_tsum s (fun k _ => inv_nonneg.mpr (weight_nonneg _ k))
  have hv : (∑ k ∈ s, (weight 3 k * ‖a k‖)^2) ≤ sob 3 a := by
    simp_rw [mul_pow]
    exact (sob_summable ha 3).sum_le_tsum s
      (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun k => (weight 2 k)⁻¹) (fun k => weight 3 k * ‖a k‖)
  simp_rw [hid] at hcs
  exact hcs.trans (mul_le_mul hu hv (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    latticeConstant_nonneg)

theorem sob_mono {a : Field} (ha : Rapid a) {s m : ℕ} (h : s ≤ m) :
    sob s a ≤ sob m a := by
  apply Summable.tsum_le_tsum _ (sob_summable ha s) (sob_summable ha m)
  intro k
  have hle : weight s k ≤ weight m k :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (radius_nonneg k)) h
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nonneg _ _) hle _) (sq_nonneg _)

private def box (n : ℕ) : Finset Mode :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem mem_box {n : ℕ} {k : Mode} : k ∈ box n ↔ inBox n k := by
  simp only [box, inBox, abs_le, Finset.mem_product, Finset.mem_Icc]

variable {β ν S : ℝ} {n : ℕ} {a : Field} {f : History}

private theorem outside (hg : Galerkin β ν a n f S) {t : ℝ} (ht : t ∈ Icc 0 S)
    {k : Mode} (hk : k ∉ box n) : f t k = 0 := by
  have h := congrFun (hg.support t ht) k
  simpa only [cut, mem_box.not.mp hk, ite_false] using h.symm

private theorem sob_box (hg : Galerkin β ν a n f S) (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    sob m (f t) = ∑ k ∈ box n, weight m k ^ 2 * ‖f t k‖ ^ 2 := by
  unfold sob energy
  apply tsum_eq_sum
  intro k hk
  simp [outside hg ht hk]

private theorem inner_pair (x y : ℂ) : inner ℝ x y = pair x y := by
  rw [Complex.inner, mul_comm]
  rfl

private theorem pair_rhs (hn : 0 ≤ ν) (β : ℝ) (x : Field) (k : Mode) :
    pair (x k) (rhs β ν x k) ≤ pair (x k) (adv x x k) := by
  have hd : 0 ≤ decayRate β ν k :=
    mul_nonneg hn (Real.rpow_nonneg (radius_nonneg _) _)
  have he : (decayRate β ν k : ℂ) * x k = decayRate β ν k • x k := by
    rw [Complex.real_smul]
  rw [← inner_pair, ← inner_pair, rhs, he, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact sub_le_self _ (mul_nonneg hd (sq_nonneg _))

/-- The dissipation has a favorable sign at every mode. -/
theorem sob_deriv_le (hg : Galerkin β ν a n f S) (hn : 0 ≤ ν)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => sob m (f s)) d (Icc 0 S) t ∧
      d ≤ 2 * ∑' k, weight m k ^ 2 * pair (f t k) (adv (f t) (f t) k) := by
  let D (k : Mode) := weight m k ^ 2 * (2 * pair (f t k) (rhs β ν (f t) k))
  have hD : ∀ k ∈ box n, HasDerivWithinAt (fun s => weight m k ^ 2 * ‖f s k‖ ^ 2)
      (D k) (Icc 0 S) t := by
    intro k hk
    simpa only [D, cut, ite_eq_left (mem_box.mp hk), inner_pair] using
      ((hg.ode t ht k).norm_sq.const_mul (weight m k ^ 2))
  refine ⟨∑ k ∈ box n, D k, ?_, ?_⟩
  · have hd := HasDerivWithinAt.fun_sum
      (A := fun k s => weight m k ^ 2 * ‖f s k‖ ^ 2) hD
    exact hd.congr (sob_box hg m) (sob_box hg m t ht)
  · rw [tsum_eq_sum (s := box n) (by
      intro k hk
      simp [pair, outside hg ht hk]), Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [show D k = 2 * (weight m k ^ 2 * pair (f t k) (rhs β ν (f t) k)) by
      unfold D; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pair_rhs hn β _ _) (sq_nonneg _)) (by norm_num)

end DSQG.GalerkinBounds
