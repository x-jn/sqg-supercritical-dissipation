/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Basic
public import Sqg.Cascade.Comparison
public import Sqg.Cascade.Scale
public import Sqg.Cascade.Gradient
public import Sqg.Cascade.Flux

/-! # Only the low modes can drive the truncated third moment -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade
open Set

variable {N β ν S T t M : ℝ} {a : Field} {f : History}

def cost (M : ℝ) : ℝ := 65536 * Real.sqrt (2 * M)

theorem cost_pos (hm : 0 < M) : 0 < cost M := by unfold cost; positivity

theorem grad_control (ha : Datum a) (hN : 1 ≤ N) :
    1024 * grad N a ≤ 65536 * Real.sqrt (N * Y N a) := by
  linarith only [grad_bound ha.2 hN]

theorem grad_control_scaled (ha : Datum a) (hN : 1 ≤ N) (β : ℝ)
    (hy : Y N a ≤ 2 * M * normScale β N) :
    1024 * grad N a ≤ cost M * N^β := by
  have hp := zero_lt_one.trans_le hN
  unfold cost
  rw [mul_assoc, ← Real.sqrt_sq (Real.rpow_nonneg hp.le β), ← Real.sqrt_mul'
    _ (sq_nonneg _), ← norm_identity β hp]
  exact (grad_control ha hN).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left hy hp.le])) (by norm_num))

theorem upper_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hN : 1 ≤ N) (ht : t ∈ Ioo 0 S) {A : ℝ} (hA : 1024 * grad N (f t) ≤ A) :
    ∃ d, HasDerivAt (fun r => Y N (f r)) d t ∧
      d ≤ A * Y N (f t) - 2 * ν * D β N (f t) := by
  refine ⟨_,Y_deriv hf hb hu hN ht,?_⟩
  have hc := (le_abs_self _).trans (flux_bound hN (Or.inl rfl)
    (hf.datum_at (Ioo_subset_Icc_self ht)))
  change F (w N) (f t) ≤ 512 * grad N (f t) * Y N (f t) at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hA (Y_nonneg hN (f t))]

/-- A low cutoff has a uniform forward interval even when all higher
derivatives of the starting field are unbounded along a sequence. -/
theorem moderate (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hN : 1 ≤ N) (hm : 0 < M)
    (hy : Y N a ≤ M * normScale β N) (hs : cost M * N^β * S ≤ 1/8) :
    Y N (f S) ≤ 2 * M * normScale β N := by
  have hp := zero_lt_one.trans_le hN
  have hmp := cost_pos hm
  have hk := norm_pos β hp
  let v := 4 * cost M * N^β * (M * normScale β N)
  have hv : 0 < v := by unfold v; positivity
  apply short_growth hf.pos (Y_cont hf hb hu hN) hv
  · rw [hf.initial]
    unfold v
    linarith only [hy, mul_pos hm hk, mul_le_mul_of_nonneg_right hs (mul_pos hm hk).le]
  intro t ht htt
  have hg := grad_control_scaled (hf.datum_at (Ioo_subset_Icc_self ht)) hN β htt
  obtain ⟨d,hd,h⟩ := upper_deriv hf hb hu hN ht hg
  refine ⟨d,hd,?_⟩
  unfold v
  have hp' := mul_pos hmp (Real.rpow_pos_of_pos hp β)
  linarith only [h,mul_le_mul_of_nonneg_left htt hp'.le, mul_nonneg hn.le (D_nonneg hN (f t) (β := β)),
    mul_pos hp' (mul_pos hm hk)]

theorem first_cutoff (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hN : 1 ≤ N) (hy : Y N a ≤ capLevel β ν N / 2)
    (hs : ν * N^β * S ≤ 512) : Y N (f S) ≤ capLevel β ν N := by
  have hp := zero_lt_one.trans_le hN
  have hk := level_pos β hn hp
  have hn' := mul_pos hn (Real.rpow_pos_of_pos hp β)
  let v := ν * N^β / 2048 * capLevel β ν N
  apply short_growth hf.pos (Y_cont hf hb hu hN) (v := v) (by unfold v; positivity)
  · rw [hf.initial]
    unfold v
    linarith only [hy,hk,mul_le_mul_of_nonneg_right hs hk.le]
  intro t ht htt
  have hg : 1024 * grad N (f t) ≤ ν * N^β / 4096 := by
    refine (grad_control (hf.datum_at (Ioo_subset_Icc_self ht)) hN).trans ?_
    refine le_trans ?_ (drift_small β hn hp (y := Y N (f t)) (by linarith only [htt,hk]))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith : N ≤ 2*N) (Y_nonneg hN (f t)))) (by norm_num)
  obtain ⟨d,hd,h⟩ := upper_deriv hf hb hu hN ht hg
  refine ⟨d,hd,?_⟩
  unfold v
  linarith only [h,mul_le_mul_of_nonneg_left htt hn'.le, mul_pos hn' hk,
    mul_nonneg hn.le (D_nonneg hN (f t) (β := β))]

end DSQG.Cascade
