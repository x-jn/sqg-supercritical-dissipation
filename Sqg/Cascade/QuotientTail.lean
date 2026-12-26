/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientTrace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An endpoint obstruction for the critical Sobolev space

No smoothness or rapid decrease is assumed for the terminal field. Critical
regularity is tested by summability, since Lean assigns zero to a divergent
infinite sum.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

open Set Filter Rayleigh
open scoped Topology

variable {β ν N T c : ℝ} {a b : Field} {f : History}

namespace Quotient

private theorem floor_le (hN : 1 ≤ N) (k : Mode) : N * v N k ≤ w N k := by
  refine (mul_le_mul_of_nonneg_right (le_max_right (radius k) N)
    (v_nonneg (zero_le_one.trans hN) k)).trans_eq ?_
  rw [v, mul_div_cancel₀ _ ((zero_lt_one.trans_le hN).trans_le (le_max_right _ _)).ne']

theorem scaled_le (hb : 1/2 < β) (hu : β ≤ 1) (hN : 1 ≤ N) (k : Mode) :
    w N k ≤ radius k ^ (4-2*β) * normScale β N := by
  have hp := zero_lt_one.trans_le hN
  by_cases hk : k = 0
  · subst k
    simp only [w, radius_zero, min_eq_left hp.le, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp.le _)
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hm := lt_min hr hp
  calc
    _ = min (radius k) N ^ (4-2*β) * min (radius k) N ^ (2*β-1) := by
      rw [← Real.rpow_add hm, show 4-2*β+(2*β-1) = 3 by ring, Real.rpow_ofNat]
      rfl
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hm.le (min_le_left _ _) (by linarith : 0 ≤ 4-2*β))
      (Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith : 0 ≤ 2*β-1))
      (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hr.le _)

theorem Z_vanishes (hb : 1/2 < β) (hu : β ≤ 1)
    (hs : Summable (fun k => radius k ^ (4-2*β) * ‖a k‖^2)) :
    Tendsto (fun N : ℝ => N * Z N a / normScale β N) atTop (𝓝 0) := by
  let H := fun (N : ℝ) (k : Mode) => N * (v N k * ‖a k‖^2) / normScale β N
  have hlim (k : Mode) : Tendsto (fun N => H N k) atTop (𝓝 0) := by
    have hpow : Tendsto (normScale β) atTop atTop :=
      tendsto_rpow_atTop (by linarith only [hb] : 0 < 2*β-1)
    refine ((tendsto_const_nhds (x:=radius k ^ 3 * ‖a k‖^2)).div_atTop hpow).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (radius k)] with N hN hk
    simp only [H, v, w, min_eq_left hk, max_eq_right hk, ← mul_assoc, mul_div_cancel₀ _ hN.ne']
  have hdom : ∀ᶠ N in atTop, ∀ k, ‖H N k‖ ≤ radius k ^ (4-2*β) * ‖a k‖^2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    intro k
    have hn := zero_lt_one.trans_le hN
    have hp : 0 < normScale β N := Real.rpow_pos_of_pos hn _
    have hv := v_nonneg hn.le k
    unfold H
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((floor_le hN k).trans (scaled_le hb hu hN k))
      (sq_nonneg ‖a k‖)).trans_eq (by ring)
  have h := tendsto_tsum_of_dominated_convergence (f:=H) (g:=fun _ => (0:ℝ)) hs hlim hdom
  simpa only [H, Z, energy, tsum_div_const, tsum_mul_left, tsum_zero] using h

end Quotient

/-- A lower bound at arbitrarily large fixed cutoffs passes all the way
to the unique Fourier trace, even without strong convergence in mass. -/
theorem critical_trace_obstruction (hf : FiniteMaximal β ν a f T)
    (hb : 1/2 < β) (hu : β ≤ 1) (hn : 0 < ν) (hc : 0 < c)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hfloor : ∃ᶠ N : ℝ in atTop, ∀ᶠ t in 𝓝[<] T, c * normScale β N ≤ N * Z N (f t)) :
    ¬ Summable (fun k => radius k ^ (4-2*β) * ‖b k‖^2) := by
  intro hs
  obtain ⟨b',_,hb',_,htrace',hd,_⟩ := hf.nonzero_trace (by linarith only [hb]) hu hn
  have he : b' = b := funext (fun k => tendsto_nhds_unique (htrace' k) (htrace k))
  subst b'
  apply hfloor
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Quotient.Z_vanishes hb hu hs).eventually (gt_mem_nhds hc)] with N hN hsmall
  intro hlarge
  have hlim := Z_trace hN hf.1 (f:=f) (fun t ht =>
    (mass_sum ((hf.2.1 t ht.1 ht.2).rapid.atTime (right_mem_Icc.mpr ht.1.le))).summable) hb' hd
  have h := ge_of_tendsto ((tendsto_const_nhds (x:=N)).mul hlim) hlarge
  exact (not_lt_of_ge ((le_div_iff₀ (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le hN) (2*β-1))).mpr h)) hsmall

end DSQG.Cascade
