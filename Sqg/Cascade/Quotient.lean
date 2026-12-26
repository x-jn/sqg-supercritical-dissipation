/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientLower
public import Sqg.Cascade.Flux
public import Sqg.Cascade.QuotientTrace

/-!
# Retention of the truncated Hamiltonian for dissipative SQG
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

open Set

variable {β ν S : ℝ} {a : Field} {f : History}

theorem Z_lower (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {N A C : ℝ} (hN : 1 ≤ N) (hA : 0 < A) (hC : 0 < C) (hcN : N ≤ C)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * grad N (f t) ≤ A)
    (hi : Y N a ≤ C * Z N a) :
    Z N a ≤ Real.exp ((A + 2 * ν * (C * Real.exp (2 * A * S)) ^ β) * S) * Z N (f S) :=
  (Quotient.ratio_propagation hf hb hu hn hN hA hC hcN
    (fun {_} hw {_} h => flux_bound hN hw h) hg hi S (right_mem_Icc.mpr hf.pos.le)).2

end DSQG.Cascade
