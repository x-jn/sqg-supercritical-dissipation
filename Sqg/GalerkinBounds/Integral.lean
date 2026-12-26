/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Tail
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A time-integrated high-frequency continuation estimate

The estimate holds on every closed subinterval of a solution starting at
zero, and on every Fourier box with the same constants. The added unit in
the logarithm allows the zero solution. The fixed low-frequency contribution
is controlled by the initial mass, with no dependence on the solution's
higher norms.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology MeasureTheory GalerkinBounds

variable {β ν S T t : ℝ} {a : Field} {f : History} {n : ℕ}

private theorem log_growth {E : ℝ → ℝ} (R : ℕ) (hS : 0 < S)
    (hc : ContinuousOn E (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 ≤ E s)
    (hC : ContinuousOn (fun s => tailMoment R (f s)) (Icc 0 S))
    (hd : ∀ s ∈ Ioo 0 S, ∃ d, HasDerivAt E d s ∧
      d ≤ 48 * (tailMoment R (f s) + lowAllowance R a) * E s) :
    Real.log (E S + 1) - Real.log (E 0 + 1) ≤
      48 * (tailIntegral R f S + S * lowAllowance R a) := by
  have pos (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < E s + 1 :=
    add_pos_of_nonneg_of_pos (hp s hs) one_pos
  have hi : IntervalIntegrable (fun s => tailMoment R (f s)) volume 0 S :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hS.le]; exact hC)
  refine le_trans (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun s => Real.log (E s + 1)) (g' := fun s => deriv E s / (E s + 1))
    (φ := fun s => 48 * (tailMoment R (f s) + lowAllowance R a)) hS.le
    ((hc.add continuousOn_const).log (fun s hs => (pos s hs).ne')) ?_
    (continuousOn_const.mul (hC.add continuousOn_const)).integrableOn_Icc ?_) ?_
  · intro s hs
    obtain ⟨d,hD,-⟩ := hd s hs
    rw [hD.deriv]
    exact ((hD.add_const 1).log (pos s (Ioo_subset_Icc_self hs)).ne').hasDerivWithinAt
  · intro s hs
    obtain ⟨d,hD,hle⟩ := hd s hs
    rw [hD.deriv, div_le_iff₀ (pos s (Ioo_subset_Icc_self hs))]
    exact hle.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg (by norm_num) (add_nonneg (tailMoment_nonneg _ _) (lowAllowance_nonneg _ _))))
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact le_rfl

private theorem order_three_upper {x : Field} (hx : Rapid x) (hr : RealMeanZero x)
    (hm : mass x ≤ mass a) (R : ℕ) :
    2 * (∑' k, weight 3 k ^ 2 * pair (x k) (adv x x k)) ≤
      48 * (tailMoment R x + lowAllowance R a) * sob 3 x := by
  have hc := (le_abs_self _).trans (sob_commutator_bound 3 hx hr)
  have he : Commutator.coeff 3 = 12 := by norm_num [Commutator.coeff]
  rw [he] at hc
  calc
    _ ≤ 2 * ((2 * 12) * (∑' k, weight 1 k * ‖x k‖) * sob 3 x) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ 2 * ((2 * 12) * (tailMoment R x + lowAllowance R a) * sob 3 x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (first_moment_le hx R hm) (by norm_num))
        (sob_nonneg _ _)) (by norm_num)
    _ = _ := by ring

theorem Solves.sob_log_tail (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (R : ℕ) :
    Real.log (sob 3 (f S) + 1) - Real.log (sob 3 a + 1) ≤
      48 * (tailIntegral R f S + S * lowAllowance R a) := by
  rw [show sob 3 a = sob 3 (f 0) by rw [hf.initial]]
  refine log_growth (E := fun s => sob 3 (f s)) R hf.pos (hf.sob_continuous hb hu 3)
    (fun _ _ => sob_nonneg _ _) (tail_cont_smooth hf R) ?_
  intro s hs
  have hi := Ioo_subset_Icc_self hs
  obtain ⟨hr,hx⟩ := hf.datum_at hi
  have hD := hf.weighted_deriv hb hu (w := fun k => weight 3 k ^ 2) (weight_square 3) hs
  refine ⟨_, hD, le_trans ?_ (order_three_upper hx hr (hf.mass_le hb hu hn hi) R)⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sub_le_self
  exact mul_nonneg hn.le (tsum_nonneg (fun k => mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg k) _)) (sq_nonneg _)))

theorem Galerkin.sob_log_tail (hg : Galerkin β ν a n f S) (ha : Rapid a)
    (hn : 0 ≤ ν) (R : ℕ) :
    Real.log (sob 3 (f S) + 1) - Real.log (sob 3 a + 1) ≤
      48 * (tailIntegral R f S + S * lowAllowance R a) := by
  have h0 : sob 3 (f 0) ≤ sob 3 a := by rw [hg.initial]; exact sob_cut_le ha _ _
  have hi := Real.log_le_log (add_pos_of_nonneg_of_pos (sob_nonneg 3 (f 0)) one_pos)
    (add_le_add_left h0 1)
  refine le_trans (sub_le_sub_left hi _) (log_growth (E := fun s => sob 3 (f s)) R hg.pos
    (fun s hs => (sob_deriv_le hg hn 3 s hs).choose_spec.1.continuousWithinAt)
    (fun _ _ => sob_nonneg _ _) (tail_cont_box hg R) ?_)
  intro s hs
  have hsc := Ioo_subset_Icc_self hs
  have hr : Rapid (f s) := (hg.support s hsc) ▸ rapid_cut n (f s)
  have hm : mass (f s) ≤ mass a := by
    refine le_trans (hg.mass_antitone hn (left_mem_Icc.mpr hg.pos.le) hsc hsc.1) ?_
    change mass (f 0) ≤ mass a
    rw [hg.initial]
    simpa only [mass, sob, weight, pow_zero, one_pow] using (sob_cut_le ha 0 n)
  obtain ⟨d,hD,hb⟩ := sob_deriv_le hg hn 3 s hsc
  exact ⟨d, hD.hasDerivAt (Icc_mem_nhds hs.1 hs.2),
    hb.trans (order_three_upper hr (hg.reality s hsc) hm R)⟩

/-- Any loss at a finite time forces logarithmic growth of the time integral
outside every fixed box. The radius may also be chosen after time t. -/
theorem FiniteMaximal.tail_lower (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ht : t ∈ Ioo 0 T) (R : ℕ) :
    Real.log (((576 * (T-t))⁻¹)^2 + 1) - Real.log (sob 3 a + 1) <
      48 * (tailIntegral R f t + t * lowAllowance R a) := by
  have hi := hf.sob_three_rate hn.le ⟨ht.1.le,ht.2⟩
  have hp : 0 < T-t := sub_pos.mpr ht.2
  have hs : ((576 * (T-t))⁻¹)^2 < sob 3 (f t) :=
    (Real.lt_sqrt (by positivity)).mp hi
  exact lt_of_lt_of_le
    (sub_lt_sub_right (Real.log_lt_log (by positivity) (add_lt_add_left hs 1)) _)
    ((hf.2.1 t ht.1 ht.2).sob_log_tail hb hu hn R)

theorem FiniteMaximal.tail_blowup (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (R : ℕ) :
    Tendsto (fun s => tailIntegral R f s) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have h := tendsto_atTop.mp (hf.sob_three_blowup hn.le)
    (Real.exp (48 * (M + T * lowAllowance R a) + Real.log (sob 3 a + 1)))
  filter_upwards [Ioo_mem_nhdsLT hf.1, h] with s hs hM
  have hlog := Real.log_le_log (Real.exp_pos _)
    (hM.trans (le_add_of_nonneg_right zero_le_one))
  rw [Real.log_exp] at hlog
  have hupper := (hf.2.1 s hs.1 hs.2).sob_log_tail hb hu hn R
  have hlow := mul_le_mul_of_nonneg_right hs.2.le (lowAllowance_nonneg R a)
  linarith only [hlog,hupper,hlow]

end DSQG
