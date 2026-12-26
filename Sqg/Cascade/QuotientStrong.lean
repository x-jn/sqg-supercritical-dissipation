/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientSharp
public import Mathlib.Analysis.PSeries

/-!
# Strong Fourier traces from terminal bounds

The hypotheses refer only to the Fourier coefficients at the endpoint.
There is no bound on a positive Sobolev norm along the solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Set Filter Floor Rayleigh
open Endpoint (scale scale_ge)
open scoped Topology

variable {a b : Field} {f : History} {β ν T M B : ℝ}

theorem strong_of_subsequence (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hfreq : ∃ᶠ N : ℝ in atTop, Power.U β N b ≤ B * N^(exponent β)) :
    Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0) := by
  by_contra h
  have hg := growth hf hb hu hn htrace h
  apply hfreq
  filter_upwards [hg.eventually (eventually_gt_atTop B),eventually_gt_atTop (0:ℝ)] with N hg' hN
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos hN (exponent β))).mp hg').not_ge

private theorem weight_bound (hb : 0 < β) (hu : β ≤ 1) (hM : 1 ≤ M) (k : Mode) :
    M * Power.v β M k ≤ radius k ^ (4-β-exponent β) * M^(exponent β) := by
  have hp := zero_lt_one.trans_le hM
  obtain ⟨h₁,h₂⟩ := exponent_range hb hu
  have hw : M * Power.v β M k ≤ Power.w β M k := by
    refine (mul_le_mul_of_nonneg_right (le_max_right (radius k) M)
      (Power.Sum.vpos β hp k)).trans_eq ?_
    rw [Power.v,mul_div_cancel₀ _ (hp.trans_le (le_max_right _ _)).ne']
  refine hw.trans ?_
  by_cases hk : k = 0
  · subst k
    rw [Power.w,radius_zero,min_eq_left hp.le,Real.zero_rpow
      (by linarith only [hu] : 4-β ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp.le _)
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hm := lt_min hr hp
  calc
    _ = min (radius k) M ^ (4-β-exponent β) * min (radius k) M ^ exponent β := by
      rw [← Real.rpow_add hm,sub_add_cancel]
      rfl
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hm.le (min_le_left _ _) (sub_nonneg.mpr h₂))
      (Real.rpow_le_rpow hm.le (min_le_right _ _) h₁)
      (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hr.le _)

/-- Terminal Sobolev regularity of order (2−β)/(1+2β) suffices.
At β=3/4 this is the homogeneous H^(1/2) space. -/
theorem strong_of_sobolev (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hreg : Summable (fun k => radius k ^ (4-β-exponent β) * ‖b k‖^2)) :
    Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨b',_,hb',_,ht,_,_⟩ := hf.nonzero_trace hb hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  apply strong_of_subsequence (B:=∑' k, radius k ^ (4-β-exponent β) * ‖b k‖^2) hf hb hu hn htrace
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
  refine hasSum_le ?_ ((Power.Sum.zSum hu hM hb').mul_left M) (hreg.hasSum.mul_right (M^exponent β))
  intro k
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (weight_bound hb hu hM k)
    (sq_nonneg ‖b k‖)).trans_eq (by ring)

/-- A logarithmic loss is allowed in the bound at all large dyadic cutoffs. -/
theorem strong_of_log_bound (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hB : 0 < B)
    (hlog : ∀ᶠ j : ℕ in atTop,
      Power.U β (scale j) b ≤ B * (scale j)^(exponent β) * (j:ℝ)^((β+1/2)⁻¹)) :
    Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0) := by
  by_contra h
  obtain ⟨hp,hs⟩ := reciprocal_series hf hb hu hn htrace h
  have hq : 0 < β+1/2 := by linarith only [hb]
  have hsum := hs.mul_left (B^(β+1/2))
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 ((hp.and hlog).and (eventually_gt_atTop 0))
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff j₀).mp
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_
    ((summable_nat_add_iff j₀).mpr hsum)
  intro i
  let j := i+j₀
  obtain ⟨⟨hU,hlog'⟩,hj⟩ := hj₀ j (Nat.le_add_left _ _)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hx := Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge j)) (exponent β)
  have hr := Real.rpow_pos_of_pos hj' ((β+1/2)⁻¹)
  have hc : ((j:ℝ)^((β+1/2)⁻¹))⁻¹ ≤ B * ((scale j)^(exponent β)/Power.U β (scale j) b) := by
    rw [← mul_div_assoc,le_div_iff₀ hU,inv_mul_le_iff₀ hr,mul_comm ((j:ℝ)^((β+1/2)⁻¹))]
    exact hlog'
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hr.le) hc hq.le
  rw [Real.inv_rpow hr.le,← Real.rpow_mul hj'.le,inv_mul_cancel₀ hq.ne', Real.rpow_one,
    Real.mul_rpow hB.le (div_nonneg hx.le hU.le)] at hpow
  exact hpow

theorem strong_half (hf : FiniteMaximal target ν a f T) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hreg : Summable (fun k => radius k * ‖b k‖^2)) :
    Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0) := by
  apply strong_of_sobolev hf (by norm_num [target]) (by norm_num [target]) hn htrace
  simpa only [show 4-target-exponent target = 1 by norm_num [target,exponent],Real.rpow_one] using hreg

end DSQG.Cascade.Defect
