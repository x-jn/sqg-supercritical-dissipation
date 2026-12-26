/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Induction

/-! # A lower bound at every sufficiently large cutoff at all late times -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set Filter Topology Cascade
open Endpoint (scale scale_ge)

variable {N ν β t T : ℝ} {a : Field} {f : History}

/-- There is a single starting index for all the observation times. -/
theorem eventually_ready (hb : 3/4 ≤ β) (hn : 0 < ν) (hT : 0 < T) (a : Field) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, Ready β ν T (scale j) a := by
  have he : 0 < 2*β-1 := by linarith only [hb]
  have hv : Tendsto (fun j : ℕ => normScale β (scale j)) atTop atTop :=
    (tendsto_rpow_atTop he).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hp := small_pos hn
  have hcost : Tendsto (fun j : ℕ => allowance β ν (scale j)) atTop atTop := by
    unfold allowance capLevel
    exact (hv.const_mul_atTop hp).atTop_div_const (by norm_num : (0:ℝ) < 128)
  have hr : Tendsto (fun j : ℕ => rate β ν (scale j) 1) atTop atTop := by
    simpa only [rate,omega,one_mul, Function.comp_def] using
      (Real.tendsto_sqrt_atTop.comp hv).const_mul_atTop hn
  have hr' : Tendsto (fun j : ℕ => 512 / rate β ν (scale j) 1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  exact eventually_atTop.1 (show ∀ᶠ j in atTop, Ready β ν T (scale j) a from
    (hr'.eventually (ge_mem_nhds (half_pos hT))).and (hcost.eventually (eventually_ge_atTop _)))

/-- The conclusion bounds the truncated Hamiltonian at the observation time
itself, including a whole interval of times per cutoff. -/
theorem pointwise (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (j : ℕ) (hr : Ready β ν T (scale j) a)
    (ht : t ∈ Ico (T/2) T) (hl : ν * (scale j)^β * (T-t) ≤ 256) :
    amplitude ν * normScale β (scale j) ≤ U (scale j) (f t) := by
  rw [amplitude_eq]
  by_contra! he
  let N := scale j
  let A := rate β ν N N
  have hN : 1 ≤ N := scale_ge j
  have hp := zero_lt_one.trans_le hN
  have hA : 0 < A := rate_pos β hn hp hp
  have hsol := hf.2.1 t ((half_pos hf.1).trans_le ht.1) ht.2
  have h0 := hr.1.trans ht.1
  have hdown := down_to_one hsol hb hu hn hN h0 hr.2 he j le_rfl
  have hstart : 512 / A ≤ t := starts β hn hp hN h0
  let u := t - 256/A
  have hu0 : 0 < u := sub_pos.mpr (lt_of_lt_of_le
    (div_lt_div_of_pos_right (by norm_num : (256:ℝ) < 512) hA) hstart)
  have hut : u ≤ t := sub_le_self _ (by positivity)
  have hT : u ∈ Ioo 0 T := ⟨hu0,hut.trans_lt ht.2⟩
  have ha : A*(T-u) = A*(T-t) + 256 := by
    unfold u
    rw [show T - (t - 256/A) = T-t + 256/A by ring, mul_add, mul_div_cancel₀ _ hA.ne']
  have hh : A*(T-t) ≤ 256 := by rwa [show A = ν * (scale j)^β from rate_diag _ _ hp]
  have hl' : 256 ≤ A*(T-u) := by linarith only [ha,mul_pos hA (sub_pos.mpr ht.2)]
  have hu' : A*(T-u) ≤ 512 := by linarith only [ha,hh]
  unfold A at hl' hu'
  rw [rate_diag _ _ hp] at hl' hu'
  have hforced := concentration hf hb hu hn hT j hl' hu'
  have hw : t - 512/A + 1/A ≤ u := by
    unfold u
    field_simp
    linarith
  have hy := smooth_at hsol hb hu hn hN le_rfl hstart hdown hw hut
  have hc := comparison_diag hb hp
  have hcost := mul_le_mul_of_nonneg_right hc (allowance_pos β hn hp).le
  have hm : Y N (f u) ≤ 32 * allowance β ν N :=
    (hy.trans ((div_le_iff₀ hp).mpr (by linarith only [hcost])))
  unfold allowance at hm
  change capLevel β ν N / 2 < Y N (f u) at hforced
  linarith only [hm,hforced,level_pos β hn hp]

end DSQG.Floor
