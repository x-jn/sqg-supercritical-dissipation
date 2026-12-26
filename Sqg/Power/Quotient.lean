/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.QuotientStatic
public import Sqg.Power.Basic
public import Sqg.Power.Flux
public import Sqg.Cascade.QuotientODE

/-!
# Retention for the truncated Hamiltonian of order 4−β

This argument uses the exact derivatives of both energies on the original
solution. Their static comparisons remain valid for every 0 < β ≤ 1.
-/

@[expose] public section
noncomputable section
namespace DSQG.Power

open Set

variable {β ν S : ℝ} {a : Field} {f : History}

namespace Quotient

/-- Propagate the comparison without ever dividing by a time-dependent energy. -/
theorem ratio_propagation (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {N A C : ℝ} (hN : 1 ≤ N) (hA : 0 < A) (hC : 0 < C) (hcN : N ≤ C)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * Cascade.grad N (f t) ≤ A)
    (hi : Y β N a ≤ C * Z β N a) :
    ∀ t ∈ Icc 0 S, Y β N (f t) ≤ C * Real.exp (2*A*t) * Z β N (f t) ∧
      Z β N a ≤ Real.exp ((A + 2*ν*(C * Real.exp (2*A*S)) ^ β) * t) * Z β N (f t) := by
  have hδ (u : ℝ) (ht : u ∈ Ioo 0 S) := hf.datum_at (Ioo_subset_Icc_self ht)
  have hflux (t : ℝ) (ht : t ∈ Ioo 0 S) {W : Mode → ℝ}
      (hw : W = w β N ∨ W = v β N) (hW : 0 ≤ energy W (f t)) :
      |Cascade.F W (f t)| ≤ A/2 * energy W (f t) := by
    refine (flux_bound hb hu hN hw (hδ t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hg t ht]) hW
  rw [← hf.initial] at hi ⊢
  refine Cascade.Quotient.compare (Y:=fun t => Y β N (f t)) (Z:=fun t => Z β N (f t))
    (D:=fun t => D β N (f t)) (G:=fun t => G β N (f t))
    (M':=fun t => 2 * (Cascade.F (w β N) (f t) - ν * D β N (f t)))
    (H':=fun t => 2 * (Cascade.F (v β N) (f t) - ν * G β N (f t))) hb hn hA hC hcN
    (Y_cont hf hb hu hN) (Z_cont hf hb hu hN)
    (fun _ ht => Y_deriv hf hb hu hN ht) (fun _ ht => Z_deriv hf hb hu hN ht)
    ?_ ?_ (fun _ _ => Z_nonneg hN _)
    (fun t ht _ hr => dispersion (hδ t ht).2 hb hu hN hr)
    (fun t ht _ hr => tangent (hδ t ht).2 hb hu hN hr) hi
  · intro t ht
    have h : Cascade.F (w β N) (f t) ≤ A/2 * Y β N (f t) :=
      (abs_le.mp (hflux t ht (Or.inl rfl) (Y_nonneg hN _))).2
    linarith only [h]
  · intro t ht
    have h : -(A/2 * Z β N (f t)) ≤ Cascade.F (v β N) (f t) :=
      (abs_le.mp (hflux t ht (Or.inr rfl) (Z_nonneg hN _))).1
    linarith only [h]

end Quotient

/-- A cap on the low modes and one initial comparison force a lower bound
at the right endpoint, uniformly over all higher Fourier modes. -/
theorem Z_lower (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {N A C : ℝ} (hN : 1 ≤ N) (hA : 0 < A) (hC : 0 < C) (hcN : N ≤ C)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * Cascade.grad N (f t) ≤ A)
    (hi : Y β N a ≤ C * Z β N a) :
    Z β N a ≤ Real.exp ((A + 2 * ν * (C * Real.exp (2 * A * S)) ^ β) * S) * Z β N (f S) :=
  (Quotient.ratio_propagation hf hb hu hn hN hA hC hcN hg hi S
    (right_mem_Icc.mpr hf.pos.le)).2

end DSQG.Power
