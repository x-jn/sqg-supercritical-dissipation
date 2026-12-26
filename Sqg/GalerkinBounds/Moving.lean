/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Tail
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Moving the inner cutoff

No regularity of the cutoff other than measurability is assumed. On a
closed interval of smooth existence the moving tail is dominated by
the corresponding fixed tail at radius zero.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology MeasureTheory

namespace GalerkinBounds

def movingIntegral (P : ℝ → ℕ) (f : History) (S : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..S, tailMoment (P s) (f s)

theorem tail_le_zero_radius {a : Field} (ha : Rapid a) (R : ℕ) :
    tailMoment R a ≤ tailMoment 0 a := by
  apply Summable.tsum_le_tsum _ (tail_summable ha R) (tail_summable ha 0)
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hk : inBox 0 k
  · have hr : inBox R k := ⟨hk.1.trans (by simp),hk.2.trans (by simp)⟩
    simp only [tailWeight,hk,hr,ite_true,le_refl]
  · simpa only [tailWeight,hk,ite_false] using tailWeight_le R k

theorem tail_zero_le {a b : Field} (ha : Rapid a) (R : ℕ) (hm : mass a ≤ mass b) :
    tailMoment 0 a ≤ tailMoment R a + lowAllowance R b := by
  refine le_trans (Summable.tsum_le_tsum (fun k => ?_) (tail_summable ha 0)
    (ha.summable_weight 1)) (first_moment_le ha R hm)
  exact mul_le_mul_of_nonneg_right (tailWeight_le _ _) (norm_nonneg _)

variable {β ν S T A K : ℝ} {a : Field} {f : History} {n : ℕ} {P : ℝ → ℕ}

theorem moving_integrable (hS : 0 < S) (hP : Measurable P)
    (hc : ∀ k, ContinuousOn (fun s => f s k) (Icc 0 S))
    (hr : ∀ s ∈ Icc 0 S, Rapid (f s))
    (hC : ContinuousOn (fun s => tailMoment 0 (f s)) (Icc 0 S)) :
    IntervalIntegrable (fun s => tailMoment (P s) (f s)) volume 0 S := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.le]
  have hI : Integrable (fun s => tailMoment 0 (f s)) (volume.restrict (Icc 0 S)) :=
    hC.integrableOn_Icc
  refine hI.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Icc (fun s hs => ?_))
  · apply AEStronglyMeasurable.tsum (f := fun k s => tailWeight (P s) k * ‖f s k‖)
    intro k
    have hm : Measurable (fun s => tailWeight (P s) k) :=
      (measurable_of_countable (fun r => tailWeight r k)).comp hP
    exact (hm.aemeasurable.mul ((hc k).norm.aemeasurable measurableSet_Icc)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (tailMoment_nonneg _ _)]
    exact tail_le_zero_radius (hr s hs) _

theorem moving_smooth (hf : Solves β ν a f S) (hP : Measurable P) :
    IntervalIntegrable (fun s => tailMoment (P s) (f s)) volume 0 S :=
  moving_integrable hf.pos hP (fun k s hs => (hf.mode_deriv s hs k).continuousWithinAt)
    (fun _ hs => hf.rapid.atTime hs) (tail_cont_smooth hf 0)

theorem moving_box (hg : Galerkin β ν a n f S) (hP : Measurable P) :
    IntervalIntegrable (fun s => tailMoment (P s) (f s)) volume 0 S :=
  moving_integrable hg.pos hP (fun k s hs => (hg.ode s hs k).continuousWithinAt)
    (fun s hs => (hg.support s hs) ▸ rapid_cut n (f s)) (tail_cont_box hg 0)

theorem moving_box_le (hg : Galerkin β ν a n f S) (hP : Measurable P) :
    movingIntegral P f S ≤ tailIntegral 0 f S := by
  have hi : IntervalIntegrable (fun s => tailMoment 0 (f s)) volume 0 S :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hg.pos.le]; exact tail_cont_box hg 0)
  exact intervalIntegral.integral_mono_on hg.pos.le (moving_box hg hP) hi
    (fun s hs => tail_le_zero_radius ((hg.support s hs) ▸ rapid_cut n (f s)) _)

theorem moving_box_mono (hg : Galerkin β ν a n f S) (hP : Measurable P)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    movingIntegral P f t ≤ movingIntegral P f S :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (fun _ => tailMoment_nonneg _ _)) (moving_box hg hP)

private theorem integral_inv_gap (hS : 0 < S) (hT : S < T) :
    IntervalIntegrable (fun s => (T - s)⁻¹) volume 0 S ∧
      (∫ s in (0 : ℝ)..S, (T - s)⁻¹) = Real.log T - Real.log (T-S) := by
  have hn : ∀ s ∈ uIcc 0 S, T-s ≠ 0 := by
    rw [uIcc_of_le hS.le]
    exact fun _ hs => (sub_pos.mpr (lt_of_le_of_lt hs.2 hT)).ne'
  have hi : IntervalIntegrable (fun s => (T - s)⁻¹) volume 0 S :=
    ContinuousOn.intervalIntegrable ((continuousOn_const.sub continuousOn_id).inv₀ hn)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -Real.log (T-s)) (f' := fun s => (T-s)⁻¹) (fun s hs => by
      have hd := (((hasDerivAt_id' s).const_sub T).log (hn s hs)).neg
      simp only [neg_div,neg_neg,one_div] at hd
      exact hd) hi
  exact ⟨hi, by simpa only [sub_zero,neg_sub_neg] using he⟩

theorem tail_moving_of_moments (hS : 0 < S) (hT : S < T)
    (hC : ContinuousOn (fun s => tailMoment 0 (f s)) (Icc 0 S))
    (hi : IntervalIntegrable (fun s => tailMoment (P s) (f s)) volume 0 S)
    (hcost : ∀ s ∈ Icc 0 S, tailMoment 0 (f s) ≤ tailMoment (P s) (f s) +
      (A * (T-s)⁻¹ + K)) :
    tailIntegral 0 f S ≤ movingIntegral P f S + (A * (Real.log T - Real.log (T-S)) + S * K) := by
  obtain ⟨hint,hval⟩ := integral_inv_gap hS hT
  have h0 : IntervalIntegrable (fun s => tailMoment 0 (f s)) volume 0 S :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hS.le]; exact hC)
  have ha := hint.const_mul A
  have hk := ha.add (intervalIntegrable_const (c := K))
  refine le_trans (intervalIntegral.integral_mono_on hS.le h0 (hi.add hk)
    hcost) ?_
  rw [intervalIntegral.integral_add hi hk, intervalIntegral.integral_add ha intervalIntegrable_const,
    intervalIntegral.integral_const_mul,hval,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact le_rfl

/-- The loss from passing to a time-dependent cutoff is at most logarithmic
when the square of the radius grows at most as the reciprocal time gap. -/
theorem tail_moving_estimate (hS : 0 < S) (hT : S < T)
    (hr : ∀ s ∈ Icc 0 S, Rapid (f s))
    (hm : ∀ s ∈ Icc 0 S, mass (f s) ≤ mass a)
    (hC : ContinuousOn (fun s => tailMoment 0 (f s)) (Icc 0 S))
    (hi : IntervalIntegrable (fun s => tailMoment (P s) (f s)) volume 0 S)
    (hcost : ∀ s ∈ Icc 0 S, lowAllowance (P s) a ≤ A * (T-s)⁻¹ + K) :
    tailIntegral 0 f S ≤ movingIntegral P f S + (A * (Real.log T - Real.log (T-S)) + S * K) :=
  tail_moving_of_moments hS hT hC hi (fun s hs =>
    (tail_zero_le (hr s hs) (P s) (hm s hs)).trans (add_le_add_right (hcost s hs) _))

/-- A concrete moving radius. The floor returns zero until the ratio reaches one. -/
def movingRadius (A T s : ℝ) : ℕ := ⌊Real.sqrt (A / (T-s))⌋₊

theorem movingRadius_measurable (A T : ℝ) : Measurable (movingRadius A T) :=
  (Real.continuous_sqrt.measurable.comp
    (measurable_const.div (measurable_const.sub measurable_id))).nat_floor

theorem movingRadius_cost (a : Field) (hA : 0 ≤ A) {s : ℝ} (hs : s < T) :
    lowAllowance (movingRadius A T s) a ≤
      5 * A * Real.sqrt (mass a) * (T-s)⁻¹ + 5 * Real.sqrt (mass a) := by
  have h := Nat.floor_le (Real.sqrt_nonneg (A / (T-s)))
  have hs2 : (movingRadius A T s : ℝ)^2 ≤ A / (T-s) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans
      (Real.sq_sqrt (div_nonneg hA (sub_pos.mpr hs).le)).le
  have hlow : (2*(movingRadius A T s : ℝ) + 1)^2 ≤ 5 * (A / (T-s)) + 5 := by
    nlinarith only [hs2,sq_nonneg ((movingRadius A T s : ℝ) - 2)]
  refine le_trans (mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg (mass a))) ?_
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem movingRadius_tendsto (hA : 0 < A) (T : ℝ) :
    Tendsto (movingRadius A T) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro N
  have hp : 0 < (N : ℝ)^2+1 := by positivity
  have hd : T - A / ((N : ℝ)^2 + 1) < T := sub_lt_self _ (div_pos hA hp)
  filter_upwards [Ioo_mem_nhdsLT hd] with s hs
  apply Nat.le_floor
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (sub_pos.mpr hs.2)).mpr
  have hh : T - s < A / ((N : ℝ)^2 + 1) := by linarith only [hs.1]
  have hc := (lt_div_iff₀ hp).mp hh
  nlinarith only [hc,hs.2]

end GalerkinBounds
end DSQG
