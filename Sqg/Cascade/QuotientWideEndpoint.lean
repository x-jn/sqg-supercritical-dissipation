/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideForward

/-!
# Returning to the established endpoint continuation criterion
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Set Filter
open Endpoint (scale scale_ge scale_succ)
open scoped Topology

variable {β ν K M T : ℝ} {a b : Field} {f : History} {σ : Set.Ioc 0 β}

theorem bound_base (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    M * (slack σ.val * (ν * M^β))^2 ≤ bound σ ν K M := by
  have hs := slack_pos σ.property.1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (freq_base σ hn hK hM) hs.le) _) hM.le

theorem bound_grows (hb : 0 < β) (hn : 0 < ν) (hK : 0 < K) :
    Tendsto (fun j : ℕ => bound σ ν K (scale j)) atTop atTop := by
  have hscale : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hs := slack_pos σ.property.1
  have hv := hscale.const_mul_atTop (show 0 < (slack σ.val * ν)^2 by positivity)
  refine tendsto_atTop_mono (fun j => ?_) hv
  have hm := scale_ge j
  have hp := zero_lt_one.trans_le hm
  rw [mul_comm]
  refine le_trans ?_ (bound_base (σ:=σ) hn hK hp)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hn.le
      (Real.one_le_rpow hm hb.le)) hs.le) _) hp.le

theorem convert_all (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (he : ∀ j, U5 (scale j) a ≤ bound σ ν K (scale j)) (i : ℕ) :
    Y5 (scale i) a ≤ 4 * bound σ ν K (scale i) := by
  by_contra! h
  have hh (j : ℕ) (hj : i ≤ j) : 4 * bound σ ν K (scale j) < Y5 (scale j) a := by
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ j _ ih =>
      have hm := scale_ge j
      have hp := zero_lt_one.trans_le hm
      rw [scale_succ]
      linarith only [ih,Y5_split ha hm,he j,(bound_step σ hu hn hK hp).2,
        bound_pos σ hn hK hp]
  obtain ⟨j,hj,hv⟩ := ((eventually_ge_atTop i).and
    ((bound_grows (σ:=σ) hb hn hK).eventually (eventually_ge_atTop (sob 5 a)))).exists
  have hs := (hh j hj).trans_le (Y5_cap ha (scale_ge j))
  change sob 5 a ≤ bound σ ν K (scale j) at hv
  linarith only [hs,hv,bound_pos σ hn hK (zero_lt_one.trans_le (scale_ge j))]

theorem to_level (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) (h : K ≤ M^(β-σ.val/2)) :
    M^5 * (4 * bound σ ν K M) ≤ Endpoint.level β (4 * slack σ.val * ν) M := by
  have hs := slack_pos σ.property.1
  have hA := freq_pos σ hn hK hM
  have he := pow_le_pow_left₀ (mul_pos hs hA).le
    (mul_le_mul_of_nonneg_left (freq_upper σ hn hM h) hs.le) 2
  unfold bound Endpoint.level
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ M^6 by positivity)]

private theorem gap_le_extra (σ : Set.Ioc 0 β) : gap σ.val ≤ 2^β - 1 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ((half_le_self σ.property.1.le).trans σ.property.2)
  refine le_trans ?_ (sub_le_sub_right h 1)
  unfold gap
  have hp : (0:ℝ) < 2^(σ.val/2) := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [sub_mul,inv_mul_cancel₀ hp.ne']
  linarith only [sq_nonneg ((2:ℝ)^(σ.val/2)-1)]

theorem slack_small (σ : Set.Ioc 0 β) (hn : 0 < ν) :
    65536 * (Endpoint.factor β * (4 * slack σ.val * ν)) ≤ ν := by
  have h := gap_le_extra σ
  have hp := (gap_pos σ.property.1).trans_le h
  unfold Endpoint.factor
  field_simp
  linarith only [slack_le σ.property.1,h,slack_pos σ.property.1]

theorem no_common_window (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    {s : ℝ} (hs : s ∈ Ioo 0 T)
    (h : ∀ t ∈ Ioo s T, ∀ j, U5 (scale j) (f t) ≤ bound σ ν K (scale j)) : False := by
  obtain ⟨i,hi⟩ := choose_start σ K
  have hd := slack_pos σ.property.1
  obtain ⟨t,ht,j,hj,hbad⟩ := Endpoint.late_tail hf hb hu hn
    (by positivity : 0 < 4 * slack σ.val * ν) (slack_small σ hn) i hs
  have hpos := hs.1.trans ht.1
  have ha := (hf.2.1 t hpos ht.2).rapid.atTime (right_mem_Icc.mpr hpos.le)
  have hm := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hj' := hi.trans (Real.rpow_le_rpow (zero_le_one.trans (scale_ge i))
    (show scale i ≤ scale j from pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj.le)
    (offset_pos σ).le)
  exact hbad.not_ge ((endpoint_compare ha hm).trans
    ((mul_le_mul_of_nonneg_left (convert_all ha hb hu hn hK (h t ht) j)
      (by positivity)).trans (to_level σ hn hK hp hj')))

/-- A terminal estimate on all dyadic radii, including the cost of starting
the argument. The free parameter K can be taken arbitrarily large. -/
theorem trace_peak (hf : FiniteMaximal β ν a f T) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hstart : width σ ν K 1 ≤ T/2) (hmass : mass a ≤ bound σ ν K 1)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) :
    ∀ J : ℕ, K ≤ (scale J)^(β-σ.val/2) → ∃ j ≤ J, bound σ ν K (scale j) ≤ factor n σ * U5 (scale j) b := by
  intro J hJ
  by_contra! h
  have he := frame_at_trace hf n hnβ hb hu hn hK hstart hmass htrace J h
  obtain ⟨s,hs,hwindow⟩ := common_window hf hb hu hn hK hstart J hJ he
  exact no_common_window hf hb hu hn hK hs hwindow

end DSQG.Cascade.Wide
