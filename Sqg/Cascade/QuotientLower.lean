/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientODE
public import Sqg.Cascade.QuotientStatic
public import Sqg.Cascade.Basic

/-!
# A lower bound for the truncated Hamiltonian at a later time

Only the first moment of frequencies at most N enters the slope control.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Set

variable {β ν S : ℝ} {a : Field} {f : History}

/-- Propagate a truncated ratio bound on a genuine solution. -/
theorem ratio_propagation (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {N A C : ℝ} (hN : 1 ≤ N) (hA : 0 < A) (hC : 0 < C) (hcN : N ≤ C)
    (hbound : ∀ {W : Mode → ℝ}, W = w N ∨ W = v N → ∀ {b : Field}, Datum b →
      |F W b| ≤ 512 * grad N b * energy W b)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * grad N (f t) ≤ A)
    (hi : Y N a ≤ C * Z N a) :
    ∀ t ∈ Icc 0 S, Y N (f t) ≤ C * Real.exp (2*A*t) * Z N (f t) ∧
      Z N a ≤ Real.exp ((A + 2*ν*(C * Real.exp (2*A*S)) ^ β) * t) * Z N (f t) := by
  have hN' := zero_lt_one.trans_le hN
  have hδ (u : ℝ) (ht : u ∈ Ioo 0 S) := hf.datum_at (Ioo_subset_Icc_self ht)
  have hflux (t : ℝ) (ht : t ∈ Ioo 0 S) {W : Mode → ℝ}
      (hw : W = w N ∨ W = v N) (hW : 0 ≤ energy W (f t)) :
      |F W (f t)| ≤ A/2 * energy W (f t) := by
    refine (hbound hw (hδ t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hg t ht]) hW
  rw [← hf.initial] at hi ⊢
  refine Quotient.compare (Y:=fun t => Y N (f t)) (Z:=fun t => Z N (f t))
    (D:=fun t => D β N (f t)) (G:=fun t => G β N (f t))
    (M':=fun t => 2 * (F (w N) (f t) - ν * D β N (f t)))
    (H':=fun t => 2 * (F (v N) (f t) - ν * G β N (f t))) hb hn hA hC hcN
    (Y_cont hf hb hu hN) (Z_cont hf hb hu hN)
    (fun _ ht => Y_deriv hf hb hu hN ht) (fun _ ht => Z_deriv hf hb hu hN ht)
    ?_ ?_ (fun _ _ => Z_nonneg hN _) ?_ ?_ hi
  · intro t ht
    have h : F (w N) (f t) ≤ A/2 * Y N (f t) :=
      (abs_le.mp (hflux t ht (Or.inl rfl) (Y_nonneg hN _))).2
    linarith only [h]
  · intro t ht
    have h : -(A/2 * Z N (f t)) ≤ F (v N) (f t) :=
      (abs_le.mp (hflux t ht (Or.inr rfl) (Z_nonneg hN _))).1
    linarith only [h]
  · intro t ht r hr
    have h := (hδ t ht).2
    exact Quotient.dispersion hb hN' hr (Y_series h hN) (Z_series h hN)
      (D_series h hN hb hu) (G_series h hN hb hu)
  · intro t ht r hr hy
    have h := (hδ t ht).2
    exact Quotient.tangent hb hu hN' hr (Y_series h hN) (Z_series h hN)
      (G_series h hN hb hu) hy

end DSQG.Cascade.Quotient
