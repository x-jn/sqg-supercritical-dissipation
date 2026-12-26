/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Basic
public import Sqg.Rayleigh.Endpoint

/-!
# Passing the truncated Hamiltonian to a Fourier trace

Unlike the truncated mass, the truncated Hamiltonian is compact on a
bounded mass ball. The result only uses convergence in the inverse
half-derivative seminorm once square summability has been established.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f : History} {N T β ν : ℝ}

namespace Quotient

private theorem w_cap (hN : 1 ≤ N) (k : Mode) : w N k ≤ N^3 :=
  pow_le_pow_left₀ (le_min (radius_nonneg k) (zero_le_one.trans hN)) (min_le_right _ _) _

private theorem v_cap (hN : 1 ≤ N) (k : Mode) : v N k ≤ N^3 * (radius k)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk,v,w,min_eq_left (zero_le_one.trans hN)]
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  rw [v, div_eq_mul_inv]
  exact mul_le_mul (w_cap hN k) (inv_anti₀ hr (le_max_left _ _))
    (inv_nonneg.mpr (le_max_of_le_left hr.le)) (pow_nonneg (zero_le_one.trans hN) _)

theorem Z_sum_l2 (hN : 1 ≤ N) (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => v N k * ‖a k‖^2) (Z N a) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (v_nonneg (zero_le_one.trans hN) k) (sq_nonneg _)) ?_
    ((ham_sum_l2 ha).mul_left (N^3)).summable)
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v_cap hN k) (sq_nonneg _)

theorem Y_sum_l2 (hN : 1 ≤ N) (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => w N k * ‖a k‖^2) (Y N a) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (w_nonneg (zero_le_one.trans hN) k) (sq_nonneg _)) ?_
    (ha.mul_left (N^3)))
  exact fun k => mul_le_mul_of_nonneg_right (w_cap hN k) (sq_nonneg _)

theorem Z_le_l2 (hN : 1 ≤ N) (ha : Summable (fun k => ‖a k‖^2)) :
    N * Z N a ≤ Y N a := by
  refine hasSum_le ?_ ((Z_sum_l2 hN ha).mul_left N) (Y_sum_l2 hN ha)
  intro k
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (le_max_right (radius k) N)
    (v_nonneg (zero_le_one.trans hN) k)).trans_eq ?_
  rw [v, mul_div_cancel₀ _ ((zero_lt_one.trans_le hN).trans_le (le_max_right _ _)).ne']

theorem abs_sq_diff (x y : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    δ * |‖x‖^2 - ‖y‖^2| ≤ δ^2 * ‖y‖^2 + (δ+1) * ‖x-y‖^2 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hxy : ‖x‖ + ‖y‖ ≤ ‖x-y‖ + 2 * ‖y‖ := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul (abs_norm_sub_norm_le x y)
    hxy (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) hδ.le
  linarith only [h, sq_nonneg (δ * ‖y‖ - ‖x-y‖)]

theorem Z_diff (hN : 1 ≤ N) (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) {δ : ℝ} (hδ : 0 < δ) :
    δ * |Z N a - Z N b| ≤ δ^2 * Z N b + (δ+1) * N^3 * ham (a-b) := by
  have hs := (Z_sum_l2 hN ha).sub (Z_sum_l2 hN hb)
  have habs := norm_tsum_le_tsum_norm hs.summable.norm
  simp only [Real.norm_eq_abs, hs.tsum_eq] at habs
  refine (mul_le_mul_of_nonneg_left habs hδ.le).trans ?_
  refine hasSum_le ?_ (hs.summable.abs.hasSum.mul_left δ) (((Z_sum_l2 hN hb).mul_left (δ^2)).add
    ((ham_sum_l2 (mass_sub ha hb).1).mul_left ((δ+1)*N^3)))
  intro k
  have hv := v_nonneg (zero_le_one.trans hN) k
  rw [← mul_sub, abs_mul, abs_of_nonneg hv, Pi.sub_apply]
  have h₁ := mul_le_mul_of_nonneg_left (abs_sq_diff (a k) (b k) hδ) hv
  have h₂ := mul_le_mul_of_nonneg_right (v_cap hN k)
    (show 0 ≤ (δ+1) * ‖a k-b k‖^2 by positivity)
  linarith only [h₁,h₂]

end Quotient

theorem Z_trace (hN : 1 ≤ N) (hT : 0 < T)
    (hs : ∀ t ∈ Ioo 0 T, Summable (fun k => ‖f t k‖^2))
    (hb : Summable (fun k => ‖b k‖^2))
    (h : Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => Z N (f t)) (𝓝[<] T) (𝓝 (Z N b)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hz := Z_nonneg hN b
  let δ := ε / (Z N b + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hcost : δ^2 * Z N b < δ * ε := by
    have he : δ * (Z N b + 1) = ε := div_mul_cancel₀ _ (by positivity)
    rw [pow_two, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith only [hδ, he]) hδ
  have hlim : Tendsto (fun t => δ^2 * Z N b + (δ+1)*N^3 * ham (f t - b))
      (𝓝[<] T) (𝓝 (δ^2 * Z N b)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x:=δ^2 * Z N b)).add
        ((tendsto_const_nhds (x:=(δ+1)*N^3)).mul h)
  filter_upwards [Ioo_mem_nhdsLT hT, hlim.eventually (gt_mem_nhds hcost)] with t ht h'
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left ((Quotient.Z_diff hN (hs t ht) hb hδ).trans_lt h') hδ.le

end DSQG.Cascade
