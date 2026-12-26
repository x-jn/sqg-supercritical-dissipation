/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Induction
public import Sqg.Power.Concentration

/-! # A lower bound at every sufficiently large cutoff at all late times -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale scale_ge)

variable {N ν β t T : ℝ} {a : Field} {f : History}

def Ready (β ν T N : ℝ) (a : Field) : Prop :=
  2 * width β / rate β ν N 1 ≤ T / 2 ∧ mass a ≤ allowance β ν N

/-- There is a single starting index for all the observation times. -/
theorem eventually_ready (hb : 0 < β) (hn : 0 < ν) (hT : 0 < T) (a : Field) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, Ready β ν T (scale j) a := by
  have hv : Tendsto (fun j : ℕ => (scale j)^β) atTop atTop :=
    (tendsto_rpow_atTop hb).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hp := sq_pos_of_pos (size_pos hb hn)
  have hcost : Tendsto (fun j : ℕ => allowance β ν (scale j)) atTop atTop := by
    unfold allowance level
    exact (hv.const_mul_atTop hp).atTop_div_const (mul_pos (by norm_num : (0:ℝ) < 16) (stepRadius_pos hb))
  have hr : Tendsto (fun j : ℕ => rate β ν (scale j) 1) atTop atTop := by
    simpa only [rate,omega,Real.one_rpow,one_mul, Function.comp_def] using
      (Real.tendsto_sqrt_atTop.comp hv).const_mul_atTop hn
  have hr' : Tendsto (fun j : ℕ => 2 * width β / rate β ν (scale j) 1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  exact eventually_atTop.1 (show ∀ᶠ j in atTop, Ready β ν T (scale j) a from
    (hr'.eventually (ge_mem_nhds (half_pos hT))).and (hcost.eventually (eventually_ge_atTop _)))

/-- The conclusion bounds the truncated Hamiltonian at the observation time
itself, including a whole interval of times per cutoff. -/
theorem pointwise (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (j : ℕ) (hr : Ready β ν T (scale j) a)
    (ht : t ∈ Ico (T/2) T) (hl : ν * (scale j)^β * (T-t) ≤ width β) :
    amplitude β ν * (scale j)^β ≤ U β (scale j) (f t) := by
  rw [amplitude_eq]
  by_contra! he
  let N := scale j
  let A := rate β ν N N
  have hN : 1 ≤ N := scale_ge j
  have hp := zero_lt_one.trans_le hN
  have hA : 0 < A := rate_pos β hn hp hp
  have hwd := width_pos hb
  have hwd' := width_ge hb hu
  have hsol := hf.2.1 t ((half_pos hf.1).trans_le ht.1) ht.2
  have h0 := hr.1.trans ht.1
  have hdown := down_to_one hsol hb hu hn hN h0 hr.2 he j le_rfl
  have hstart : 2 * width β / A ≤ t := starts hb hn hp hN h0
  let u := t - width β/A
  have hu0 : 0 < u := sub_pos.mpr (lt_of_lt_of_le
    (div_lt_div_of_pos_right (by linarith only [hwd] : width β < 2 * width β) hA) hstart)
  have hut : u ≤ t := sub_le_self _ (by positivity)
  have hT : u ∈ Ioo 0 T := ⟨hu0,hut.trans_lt ht.2⟩
  have ha : A*(T-u) = A*(T-t) + width β := by
    unfold u
    rw [show T - (t - width β/A) = T-t + width β/A by ring, mul_add, mul_div_cancel₀ _ hA.ne']
  have hh : A*(T-t) ≤ width β := by rwa [show A = ν * (scale j)^β from rate_diag _ _ hp]
  have hl' : width β ≤ A*(T-u) := by linarith only [ha,mul_pos hA (sub_pos.mpr ht.2)]
  have hu' : A*(T-u) ≤ 2 * width β := by linarith only [ha,hh]
  unfold A at hl' hu'
  rw [rate_diag _ _ hp] at hl' hu'
  have hforced := concentration hf hb hu hn hT j hl' hu'
  have hw : t - 2 * width β/A + 1/A ≤ u := by
    unfold u
    field_simp
    linarith only [hwd']
  have hy := smooth_at hsol hb hu hn hN le_rfl hstart hdown hw hut
  rw [comparison_diag hb hp] at hy
  have hr := stepRadius_pos hb
  have htiny : Y β N (f u) ≤ level β ν N / 8 := by
    refine hy.trans_eq ?_
    rw [allowance]
    field_simp
    ring
  change level β ν N / 2 < Y β N (f u) at hforced
  linarith only [htiny,hforced,level_pos hb hn hp]

end DSQG.Power
