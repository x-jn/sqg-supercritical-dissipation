/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Pointwise
public import Sqg.Power.Sum
public import Sqg.Cascade.QuotientTail

/-! # The adapted weights on the actual weak trace -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale scale_ge)

variable {β ν N t T : ℝ} {a b : Field} {f : History}

private theorem lift_sum (hu : β ≤ 1) (hN : 1 ≤ N) (ha : Summable (fun k => ‖a k‖^2)) :
    Summable (fun k => ‖Quotient.lift β N a k‖^2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (ha.mul_left (N^(1-β)))
  intro k
  rw [Quotient.norm_lift hN]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (le_min (radius_nonneg k) (zero_le_one.trans hN)) (min_le_right _ _)
    (sub_nonneg.mpr hu)) (sq_nonneg _)

private theorem lift_bound (hu : β ≤ 1) (hN : 1 ≤ N)
    (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    ham (Quotient.lift β N a - Quotient.lift β N b) ≤ N^(1-β) * ham (a-b) := by
  have hp : Quotient.lift β N a - Quotient.lift β N b = Quotient.lift β N (a-b) := by
    ext k : 1
    simp only [Quotient.lift, Pi.sub_apply, smul_sub]
  rw [hp]
  have hs := (Rayleigh.mass_sub ha hb).1
  refine hasSum_le (fun k => ?_) (Rayleigh.ham_sum_l2 (lift_sum hu hN hs))
    ((Rayleigh.ham_sum_l2 hs).mul_left _)
  rw [Quotient.norm_lift hN, mul_left_comm (N^(1-β))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (le_min (radius_nonneg k) (zero_le_one.trans hN)) (min_le_right _ _)
    (sub_nonneg.mpr hu)) (sq_nonneg _)) (inv_nonneg.mpr (radius_nonneg _))

theorem Z_trace (hu : β ≤ 1) (hN : 1 ≤ N) (hT : 0 < T)
    (hs : ∀ t ∈ Ioo 0 T, Summable (fun k => ‖f t k‖^2))
    (hb : Summable (fun k => ‖b k‖^2))
    (h : Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => Z β N (f t)) (𝓝[<] T) (𝓝 (Z β N b)) := by
  have h' : Tendsto (fun t => ham (Quotient.lift β N (f t) - Quotient.lift β N b))
      (𝓝[<] T) (𝓝 0) := by
    have ht := h.const_mul (N^(1-β))
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun t => tsum_nonneg (fun k =>
        mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _))
    · filter_upwards [Ioo_mem_nhdsLT hT] with t htime
      exact lift_bound hu hN (hs t htime) hb
  simpa only [Quotient.Z_lift hu hN] using
    (Cascade.Z_trace hN hT (f := fun t => Quotient.lift β N (f t))
      (fun t ht => lift_sum hu hN (hs t ht)) (lift_sum hu hN hb) h')

/-- The weights on both sides are evaluated at a fixed frequency cutoff
as time tends to the endpoint. -/
theorem eventually_above (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (j : ℕ) (hr : Ready β ν T (scale j) a) :
    ∀ᶠ t in 𝓝[<] T, amplitude β ν * (scale j)^β ≤ U β (scale j) (f t) := by
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  have hl : Tendsto (fun t => ν * (scale j)^β * (T-t)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := T)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := T) (s := Iio T)))).const_mul
        (ν * (scale j)^β)
  filter_upwards [ht,hl.eventually (ge_mem_nhds (width_pos hb))] with t htime hs
  exact pointwise hf hb hu hn j hr ⟨htime.1.le,htime.2⟩ hs

theorem at_trace (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (j : ℕ) (hr : Ready β ν T (scale j) a) :
    amplitude β ν * (scale j)^β ≤ U β (scale j) b := by
  obtain ⟨b',-,hb',-,ht,hd,-⟩ := hf.nonzero_trace hb hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  have hZ := Z_trace hu (scale_ge j) hf.1 (f := f) (fun t hu' =>
    (Rayleigh.mass_sum ((hf.2.1 t hu'.1 hu'.2).rapid.atTime
      (right_mem_Icc.mpr hu'.1.le))).summable) hb' hd
  exact ge_of_tendsto (hZ.const_mul (scale j)) (eventually_above hf hb hu hn j hr)

/-- The lower bounds on a trace do not assume conservation of mass at T. -/
theorem terminal (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ b : Field, RealMeanZero b ∧ Summable (fun k => ‖b k‖^2) ∧ mass b ≤ mass a ∧
      (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) ∧
      Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0) ∧
      (∀ᶠ j : ℕ in atTop, amplitude β ν * (scale j)^β ≤ U β (scale j) b) ∧
      (¬ Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖b k‖^2)) ∧
      ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) → Antitone g → ¬ Summable g →
        ¬ Summable (fun k => g (Floor.Weighted.band k) * radius k ^ (4-2*β) * ‖b k‖^2) := by
  obtain ⟨b,hr,hs,hm,ht,hd,-⟩ := hf.nonzero_trace hb hu hn
  obtain ⟨i,hi⟩ := eventually_ready hb hn hf.1 a
  have h : ∀ j ≥ i, amplitude β ν * (scale j)^β ≤ U β (scale j) b :=
    fun j hj => at_trace hf hb hu hn ht j (hi j hj)
  exact ⟨b,hr,hs,hm,ht,hd,eventually_atTop.2 ⟨i,h⟩,
    obstruction_log hb hu (amplitude_pos hb hn) hs i h,
    fun _ h0 hm' hd' => obstruction_monotone hb hu (amplitude_pos hb hn) h0 hm' hd' hs i h⟩

theorem rates (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∀ᶠ t in 𝓝[<] T,
      amplitude β ν / (2*sumFactor β) * Real.log (1/(T-t)) ≤ Cascade.critical β (f t) ∧
      amplitude β ν / (4*sumFactor β) * Real.log (Real.log (1/(T-t))) ≤
        Floor.weightedCritical β (f t) := by
  obtain ⟨i,hi⟩ := eventually_ready hb hn hf.1 a
  apply growth_rates hb hu hn (amplitude_pos hb hn) i
  · filter_upwards [Ioo_mem_nhdsLT hf.1] with t ht
    exact (hf.2.1 t ht.1 ht.2).rapid.atTime (right_mem_Icc.mpr ht.1.le)
  · filter_upwards [Ioo_mem_nhdsLT (half_lt_self hf.1)] with t ht
    exact fun j hj h => pointwise hf hb hu hn j (hi j hj) (Ioo_subset_Ico_self ht)
      (h.trans (by linarith only [width_ge hb hu]))

theorem independent_cutoffs (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) {g : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ g j) (hm : Antitone g) (hd : ¬ Summable g) :
    Tendsto (fun p : ℝ × ℕ => Floor.Weighted.truncated β g p.2 (f p.1))
      ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨i, hi⟩ := eventually_ready hb hn hf.1 a
  apply truncated_divergence (M := mass a) (f := f) hb hu (amplitude_pos hb hn) h0 hm hd
  · filter_upwards [Ioo_mem_nhdsLT hf.1] with t ht
    have hs := hf.2.1 t ht.1 ht.2
    have hv : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
    exact ⟨(Rayleigh.mass_sum (hs.rapid.atTime hv)).summable, hs.mass_le hb hu hn hv⟩
  · exact eventually_atTop.2 ⟨i,fun j hj => eventually_above hf hb hu hn j (hi j hj)⟩

end DSQG.Power
