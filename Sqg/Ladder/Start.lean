/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Room for the observation interval and exclusion of a last contact

For each fixed positive dissipation power the dyadic time factor grows
faster than both polynomial costs. At the bottom radius the smooth
forward energy inequality gives a uniform upper bound.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder

open Filter Set
open Endpoint (scale scale_ge)
open scoped Topology

private theorem time_ratio {β : ℝ} (hb : 0 < β) (ν : ℝ) :
    Tendsto (fun J : ℕ => (Cascade.Wide.span β + J + 1) / (ν * (scale J)^β))
      atTop (𝓝 0) := by
  have hr : (1:ℝ) < 2^β := Real.one_lt_rpow (by norm_num) hb
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h := (((h₀.const_mul (Cascade.Wide.span β)).add h₁).add h₀).div_const ν
  simp only [mul_zero, zero_add, zero_div] at h
  refine h.congr fun J => ?_
  rw [scale, ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2), div_mul_eq_div_div_swap]
  simp only [pow_zero, pow_one, ← mul_div_assoc, mul_one, ← add_div]

private theorem base_ratio {β : ℝ} (hb : 0 < β) (ν : ℝ) :
    Tendsto (fun J : ℕ => base J ^ 4 / (ν * (scale J)^β)) atTop (𝓝 0) := by
  have hr : (1:ℝ) < 2^β := Real.one_lt_rpow (by norm_num) hb
  have h₄ := tendsto_pow_const_div_const_pow_of_one_lt 4 hr
  have h := ((h₄.comp (tendsto_add_atTop_nat 16)).mul_const (((2:ℝ)^β)^16)).div_const ν
  simp only [zero_mul, zero_div] at h
  refine h.congr fun J => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, base, scale,
    ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2), pow_add]
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity), div_mul_eq_div_div_swap]

/-- One eventual choice of J gives enough time for the full descent and
puts the initial mass strictly below the final barrier after normalization. -/
theorem ready {β ν T δ : ℝ} (hb : 0 < β) (hn : 0 < ν) (ht : 0 < T) (hd : 0 < δ)
    (a : Field) : ∀ᶠ J : ℕ in atTop,
      Cascade.Wide.span β + J + 1 < ν * (scale J)^β * (T/2) ∧
      mass a / (ν * (scale J)^β)^2 < bar δ J := by
  have hm : Tendsto (fun J : ℕ => mass a * (base J ^ 4 / (ν * (scale J)^β))^2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((base_ratio hb ν).pow 2).const_mul (mass a)
  filter_upwards [(time_ratio hb ν).eventually (gt_mem_nhds (half_pos ht)),
    hm.eventually (gt_mem_nhds (sq_pos_of_pos hd))] with J hj hJ
  have hp := mul_pos hn (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge J)) β)
  refine ⟨(div_lt_iff₀' hp).mp hj, ?_⟩
  rw [bar, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hp) (by unfold base; positivity)]
  change mass a * (base J ^ 4 / (ν * (scale J)^β))^2 < δ^2 at hJ
  rw [div_pow, ← mul_div_assoc] at hJ
  exact (div_lt_iff₀ (sq_pos_of_pos hp)).mp hJ

/-- At index J the frequency radius is one. Its weighted energy is at
most the ordinary mass, which never exceeds the initial mass. -/
theorem Frame.last (p : Frame) {δ : ℝ} (hm : mass p.a / p.K^2 < bar δ p.J)
    {z : ℝ} (hz : z ∈ Icc 0 p.top) : p.h p.J z < bar δ p.J := by
  have ht := p.time_mem hz
  have hf := p.hf.2.1 _ ht.1 ht.2
  have h₁ : Cascade.Wide.Z5 1 (p.path z) ≤ mass (p.path z) := by
    simpa only [Cascade.Wide.U5, one_mul] using Cascade.Wide.U5_one (p.path_datum hz).2
  have h₂ : mass (p.path z) ≤ mass p.a :=
    hf.mass_le p.hb p.hu p.hn (right_mem_Icc.mpr ht.1.le)
  rw [Frame.h, p.M_last]
  exact (div_le_div_of_nonneg_right (h₁.trans h₂) (sq_nonneg _)).trans_lt hm

end DSQG.Ladder
