/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Quantitative
public import Sqg.Balances
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The time integral of a high-frequency Fourier moment

The quantity is used only for solutions on a closed interval. The
corresponding series are then absolutely convergent at every time and
the integrands are continuous, including at both endpoints.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set MeasureTheory

namespace GalerkinBounds

def tailWeight (R : ℕ) (k : Mode) : ℝ := if inBox R k then 0 else weight 1 k

def tailMoment (R : ℕ) (a : Field) : ℝ := ∑' k, tailWeight R k * ‖a k‖

def tailIntegral (R : ℕ) (g : History) (S : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..S, tailMoment R (g t)

/-- The low-frequency contribution is bounded by this constant uniformly
in the approximation, with quadratic dependence on the box radius. -/
def lowAllowance (R : ℕ) (a : Field) : ℝ := (2*(R : ℝ) + 1)^2 * Real.sqrt (mass a)

theorem lowAllowance_nonneg (R : ℕ) (a : Field) : 0 ≤ lowAllowance R a :=
  mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem tailWeight_nonneg (R : ℕ) (k : Mode) : 0 ≤ tailWeight R k := by
  unfold tailWeight
  split
  · exact le_rfl
  · exact weight_nonneg _ _

theorem tailWeight_le (R : ℕ) (k : Mode) : tailWeight R k ≤ weight 1 k := by
  unfold tailWeight
  split
  · exact weight_nonneg _ _
  · exact le_rfl

theorem tailMoment_nonneg (R : ℕ) (a : Field) : 0 ≤ tailMoment R a :=
  tsum_nonneg (fun k => mul_nonneg (tailWeight_nonneg _ k) (norm_nonneg _))

theorem tail_summable {a : Field} (ha : Rapid a) (R : ℕ) :
    Summable (fun k => tailWeight R k * ‖a k‖) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tailWeight_nonneg _ k) (norm_nonneg _))
    (fun k => ?_) (ha.summable_weight 1)
  exact mul_le_mul_of_nonneg_right (tailWeight_le _ _) (norm_nonneg _)

theorem tail_le_three {a : Field} (ha : Rapid a) (R : ℕ) :
    tailMoment R a ≤ 3 * Real.sqrt (sob 3 a) := by
  have h : Real.sqrt latticeConstant ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,latticeConstant_le.trans (by norm_num)⟩
  refine le_trans (Summable.tsum_le_tsum (fun k => ?_) (tail_summable ha R)
      (ha.summable_weight 1)) ((gradient_le_three ha).trans ?_)
  · exact mul_le_mul_of_nonneg_right (tailWeight_le _ _) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

def square (R : ℕ) : Finset Mode :=
  Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)

theorem mem_square {R : ℕ} {k : Mode} : k ∈ square R ↔ inBox R k := by
  simp only [square, inBox, abs_le, Finset.mem_product, Finset.mem_Icc]

private theorem size_square (R : ℕ) : ((square R).card : ℝ) = (2*(R:ℝ) + 1)^2 := by
  have hc : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℤ) = 2 * (R : ℤ) + 1 := by
    rw [Int.card_Icc]
    omega
  have hr : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) = 2 * (R : ℝ) + 1 := by
    exact_mod_cast hc
  rw [square, Finset.card_product, Nat.cast_mul, hr, sq]

private theorem box_weight {R : ℕ} {k : Mode} (hk : k ∈ square R) :
    weight 1 k ≤ 2*(R:ℝ) + 1 := by
  obtain ⟨hx,hy⟩ := mem_square.mp hk
  have hxr : |(k.1 : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hx
  have hyr : |(k.2 : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hy
  have hp : radius k ≤ 2*(R:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hxr 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hyr 2
    rw [sq_abs] at h₁ h₂
    nlinarith only [h₁,h₂,sq_nonneg (R:ℝ)]
  rw [weight, pow_one]
  linarith only [hp]

private theorem low_sum {a : Field} (ha : Rapid a) (R : ℕ) :
    (∑ k ∈ square R, weight 1 k * ‖a k‖) ≤ lowAllowance R a := by
  let L := 2*(R:ℝ)+1
  have hs : Summable (fun k => ‖a k‖^2) := by simpa [weight] using sob_summable ha 0
  have hsq : (∑ k ∈ square R, ‖a k‖^2) ≤ mass a := by
    simpa only [mass,energy,one_mul] using hs.sum_le_tsum (square R) (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (square R) (fun _ => (1:ℝ)) (fun k => ‖a k‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,size_square] at hcs
  have haux : (∑ k ∈ square R, ‖a k‖) ≤ L * Real.sqrt (mass a) := by
    have h : (∑ k ∈ square R, ‖a k‖)^2 ≤ L^2 * mass a :=
      hcs.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
    simpa only [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (show 0 ≤ L by unfold L; positivity)]
      using Real.le_sqrt_of_sq_le h
  calc
    _ ≤ ∑ k ∈ square R, L * ‖a k‖ := Finset.sum_le_sum
      (fun _ hk => mul_le_mul_of_nonneg_right (box_weight hk) (norm_nonneg _))
    _ = L * ∑ k ∈ square R, ‖a k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ L * (L * Real.sqrt (mass a)) :=
      mul_le_mul_of_nonneg_left haux (by unfold L; positivity)
    _ = lowAllowance R a := by unfold lowAllowance L; ring

theorem first_moment_le {a b : Field} (ha : Rapid a) (R : ℕ) (hm : mass a ≤ mass b) :
    (∑' k, weight 1 k * ‖a k‖) ≤ tailMoment R a + lowAllowance R b := by
  have hlow : lowAllowance R a ≤ lowAllowance R b :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (sq_nonneg _)
  rw [add_comm, ← sub_le_iff_le_add, tailMoment,
    ← (ha.summable_weight 1).tsum_sub (tail_summable ha R)]
  rw [tsum_eq_sum (s := square R) (by
    intro k hk
    simp [tailWeight,mem_square.not.mp hk])]
  refine le_trans (le_of_eq ?_) ((low_sum ha R).trans hlow)
  exact Finset.sum_congr rfl (fun k hk => by simp [tailWeight,mem_square.mp hk])

variable {β ν S : ℝ} {a : Field} {f : History} {n : ℕ}

theorem tail_cont_smooth (hf : Solves β ν a f S) (R : ℕ) :
    ContinuousOn (fun t => tailMoment R (f t)) (Icc 0 S) := by
  obtain ⟨b, hb, h⟩ := hf.rapid 1
  apply continuousOn_tsum (f := fun k t => tailWeight R k * ‖f t k‖) _ hb
  · intro k t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tailWeight_nonneg _ _) (norm_nonneg _))]
    exact le_trans (mul_le_mul_of_nonneg_right (tailWeight_le _ _) (norm_nonneg _)) (h t ht k)
  · intro k
    have hc : ContinuousOn (fun t => f t k) (Icc 0 S) :=
      fun t ht => (hf.mode_deriv t ht k).continuousWithinAt
    exact continuousOn_const.mul hc.norm

theorem tail_cont_box (hg : Galerkin β ν a n f S) (R : ℕ) :
    ContinuousOn (fun t => tailMoment R (f t)) (Icc 0 S) := by
  have hc (k : Mode) : ContinuousOn (fun t => f t k) (Icc 0 S) :=
    fun t ht => (hg.ode t ht k).continuousWithinAt
  have hf : ContinuousOn (fun t => ∑ k ∈ square n, tailWeight R k * ‖f t k‖) (Icc 0 S) :=
    continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (hc k).norm)
  refine hf.congr (fun t ht => ?_)
  apply tsum_eq_sum
  intro k hk
  have hz : f t k = 0 := by
    simpa only [cut,mem_square.not.mp hk,ite_false] using (congrFun (hg.support t ht) k).symm
  simp [hz]

end GalerkinBounds
end DSQG
