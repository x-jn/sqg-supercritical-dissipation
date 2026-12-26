/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientClock
public import Sqg.Floor.Window
public import Sqg.Power.Trace

/-!
# Terminal intervals calibrated by the observed trace

The budget combines the actual terminal value with the scale where
dissipation and low-mode transport share the same time interval.
No concentration estimate or comparison with a second solution is used.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Set Filter Floor Rayleigh
open Endpoint (scale scale_ge scale_succ)
open scoped Topology

variable {a b : Field} {f : History} {T t β ν M K : ℝ}

theorem U_limit (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) (hM : 1 ≤ M) :
    Tendsto (fun t => Power.U β M (f t)) (𝓝[<] T) (𝓝 (Power.U β M b)) := by
  obtain ⟨b',_,hb',_,ht,hd,_⟩ := hf.nonzero_trace hb hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  exact (Power.Z_trace hu hM hf.1 (f:=f) (fun t hu' =>
    (mass_sum ((hf.2.1 t hu'.1 hu'.2).rapid.atTime
      (right_mem_Icc.mpr hu'.1.le))).summable) hb' hd).const_mul M

theorem trace_mono (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) (hK : 1 ≤ K) (h : K ≤ M) :
    Power.U β K b ≤ Power.U β M b := by
  refine le_of_tendsto_of_tendsto (U_limit hf hb hu hn htrace hK)
    (U_limit hf hb hu hn htrace (hK.trans h)) ?_
  filter_upwards [Ioo_mem_nhdsLT hf.1] with s hs
  exact Power.U_mono ((hf.2.1 s hs.1 hs.2).rapid.atTime (right_mem_Icc.mpr hs.1.le)) hb hu hK h

theorem clock_grows (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (j : ℕ) : (2:ℝ)^(β/2) * clock β ν (scale j) a b ≤ clock β ν (scale (j+1)) a b := by
  have hj := scale_ge j
  have hp := zero_lt_one.trans_le hj
  have he : scale j ≤ 2 * scale j := by linarith only [hj]
  have h : budget β (scale j) b ≤ budget β (2 * scale j) b :=
    add_le_add (Real.rpow_le_rpow hp.le he (exponent_range hb hu).1)
      (trace_mono hf hb hu hn htrace hj he)
  rw [scale_succ,clock,clock,mul_left_comm,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,
    mul_assoc ((2:ℝ)^β),Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2^β),
    sqrt_pow β (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (coefficient_pos hb hn a).le
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h
    (Real.rpow_nonneg hp.le β))) (by positivity)

theorem late_dyadic (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hT : 0 < T) (a b : Field) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, 1 / clock β ν (scale j) a b ≤ T/2 := by
  have hscale : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hr : Tendsto (fun j : ℕ => clock β ν (scale j) a b) atTop atTop := by
    have hscale' : Tendsto (fun j => (scale j)^β) atTop atTop :=
      (tendsto_rpow_atTop hb).comp hscale
    have h := (Real.tendsto_sqrt_atTop.comp hscale').const_mul_atTop (coefficient_pos hb hn a)
    refine tendsto_atTop_mono (fun j => ?_) h
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_mul_of_one_le_right
      (Real.rpow_nonneg (zero_le_one.trans (scale_ge j)) β) (budget_one hb hu (scale_ge j) b))) (coefficient_pos hb hn a).le
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hr
  exact eventually_atTop.1 (h.eventually (ge_mem_nhds (half_pos hT)))

private theorem before (hf : Solves β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hM : 1 ≤ M) (ht : t ∈ Ioo 0 T)
    (hd : T-t ≤ 1 / clock β ν M a b)
    (hend : Power.U β M (f T) < budget β M b) : Power.U β M (f t) ≤ 2*budget β M b := by
  let E := fun u => Power.U β M (f u)
  let A := clock β ν M a b
  let B := budget β M b
  have hA : 0 < A := clock_pos hb hn hM a b
  have hB : 0 < B := budget_pos β hM b
  have hend' : E T < B := hend
  have hc : ContinuousOn E (Icc 0 T) := continuousOn_const.mul (Power.Z_cont hf hb hu hM)
  by_contra! h
  obtain ⟨s,hs,he,hrest⟩ := last_crossing ht.2.le (hc.mono (Icc_subset_Icc_left ht.1.le))
    (hend'.trans (show B < 2*B by linarith only [hB])) ⟨t,left_mem_Icc.mpr ht.2.le,h⟩
  have hs0 := ht.1.trans_le hs.1
  obtain ⟨r,hr,heq⟩ := exists_hasDerivAt_eq_slope E
    (fun u => M * (2 * (F (Power.v β M) (f u) - ν * Power.G β M (f u)))) hs.2
    (hc.mono (Icc_subset_Icc_left hs0.le))
    (fun u h => (Power.Z_deriv hf hb hu hM ⟨hs0.trans h.1,h.2⟩).const_mul M)
  have hr0 : r ∈ Icc 0 T := ⟨(hs0.trans hr.1).le,hr.2.le⟩
  have hl := lower_slope (hf.datum_at hr0) hb hu hn hM (hf.mass_le hb hu hn hr0)
    (hrest r ⟨hr.1.le,hr.2.le⟩)
  rw [heq] at hl
  have hl' : -(A * B) * (T-s) ≤ E T - E s := (le_div_iff₀ (sub_pos.mpr hs.2)).mp hl
  have htime : (T-s) * A ≤ 1 :=
    (le_div_iff₀ hA).mp ((sub_le_sub_left hs.1 T).trans hd)
  linarith only [he,hend',hl',mul_le_mul_of_nonneg_right htime hB.le]

/-- A terminal value controls a whole left neighborhood.
The inequalities hold at every real cutoff at least one. -/
theorem terminal_interval (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hM : 1 ≤ M) (ht : t ∈ Ioo 0 T) (hd : T-t ≤ 1 / clock β ν M a b) :
    Power.U β M (f t) ≤ 2 * budget β M b ∧ grad M (f t) ≤ clock β ν M a b := by
  have he : Power.U β M b < budget β M b :=
    lt_add_of_pos_left _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)
  have hlim := U_limit hf hb hu hn htrace hM
  obtain ⟨s,hs,hsmall⟩ := ((show ∀ᶠ s in 𝓝[<] T, s ∈ Ioo t T from
    Ioo_mem_nhdsLT ht.2).and (hlim.eventually (gt_mem_nhds he))).exists
  have hsol := hf.2.1 s (ht.1.trans hs.1) hs.2
  have h := before hsol hb hu hn hM ⟨ht.1,hs.1⟩
    ((sub_le_sub_right hs.2.le t).trans hd) hsmall
  exact ⟨h,grad_le_clock (hsol.rapid.atTime ⟨ht.1.le,hs.1.le⟩) hb hu hn hM h⟩

end DSQG.Cascade.Defect
