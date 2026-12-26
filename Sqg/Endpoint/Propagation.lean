/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Comparison
public import Sqg.Endpoint.Basic
public import Sqg.Endpoint.Gradient
public import Sqg.Endpoint.Flux

/-! # Propagation at the critical power, including the infinite tail -/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint
open Filter Set Topology

variable {β ν R L B S : ℝ} {a b : Field} {f : History}

def Tail (β B : ℝ) (i : ℕ) (a : Field) : Prop :=
  ∀ l, i < l → Y (scale l) a ≤ level β B (scale l)

def drift (i : ℕ) (a : Field) : ℝ := 10 * (scale i)^2 * Real.sqrt (mass a)

theorem factor_pos (hb : 0 < β) : 0 < factor β :=
  div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb))

theorem dyadic_large {j : ℕ} (hj : 1 < scale j) : 2 ≤ scale j := by
  cases j with
  | zero => norm_num [scale] at hj
  | succ j => rw [scale_succ]; linarith only [scale_ge j]

theorem inward {i : ℕ} {N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hB : 0 < B)
    (hs : 65536 * (factor β * B) ≤ ν) (hN : 2 ≤ N) (hR : 0 < R)
    (hA : 65536 * drift i a ≤ ν * R^β)
    (hb' : Datum b) (hm : mass b ≤ mass a)
    (ht : Tail β B i b) (hy : 0 < Y N b) (hl : R^β * Y N b ≤ 4 * D β N b) :
    flux N b < ν * D β N b := by
  have hp := factor_pos hb
  refine absorb hn hR hy hl hA hs ?_
  refine flux_bound hb hu hN hb' (by unfold drift; positivity) (by positivity) ?_
  intro r hr
  refine (Gradient.bound_tail hb hu hB.le hb'.2 i ht (zero_lt_one.trans_le hr)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)) le_rfl

theorem strict_contact (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hi : Admissible β ν B L a) (ha : Datum b) (hm : mass b ≤ mass a)
    (he : excess b ≤ excess a) (ht : Envelope β B b) (j : ℕ)
    (hc : Y (scale j) b = level β B (scale j)) :
    flux (scale j) b < ν * D β (scale j) b := by
  obtain ⟨hB, hL, hs, hA, hE, -⟩ := hi
  have hR := scale_ge j
  have hgt : L < scale j := by
    by_contra! hle
    have hy := (Y_le_excess ha.2 hR).trans
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * scale j^10))
    exact (scale_cost hb hu hB hR hle hE).not_ge (hc.ge.trans hy)
  have hl : 65536 * drift 0 a ≤ ν * scale j ^ β := by
    simpa [drift, scale] using hA.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hL) hgt.le hb.le) hn.le)
  refine inward hb hu hn hB hs (dyadic_large (hL.trans_lt hgt)) (zero_lt_one.trans_le hR) hl ha hm
    (fun i _ => ht i) (hc.symm ▸ level_pos hB (zero_lt_one.trans_le hR)) ?_
  cases j with
  | zero => exact (hgt.not_ge (by simpa [scale] using hL)).elim
  | succ j =>
    rw [scale_succ] at hc ⊢
    exact scale_loss hb hu (scale_ge j) hB hc (ht j)
      (D_lower ha.2 hb hu (scale_ge j))

theorem propagate (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hi : Admissible β ν B L a) :
    Envelope β B (f S) := by
  obtain ⟨n,hn'⟩ := compact_tail hf hb hu hi.1
  apply simultaneous_barrier (E := fun j s => Y (scale j) (f s)) hf.pos
    (fun j => Y_cont hf hb hu (scale j))
  · rw [hf.initial]
    exact hi.2.2.2.2.2
  · exact ⟨n, fun j hj t ht =>
      (Y_le_sob (hf.datum_at ht).2 (scale j)).trans_lt (hn' j hj t ht)⟩
  · intro t ht he j hj
    have ht' := Ioo_subset_Icc_self ht
    have hs := strict_contact hb hu hn hi (hf.datum_at ht') (hf.mass_le hb hu hn ht')
      (hf.excess_le hb hu hn ht') he j hj
    exact ⟨_, Y_deriv hf hb hu _ ht,
      mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hs)⟩

end DSQG.Endpoint
