/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideLift

/-! # Retention for the fifth-order pair

The comparison principle from Sqg.Cascade.QuotientODE is unchanged.
The static estimates act on the lifted field, while the balances use
the fifth-order pair on the physical solution. -/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Set

variable {β ν S : ℝ} {a : Field} {f : History}

/-- Propagate a truncated ratio bound on a genuine solution. -/
theorem wide_ratio (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {N A C : ℝ} (hN : 1 ≤ N) (hA : 0 < A) (hC : 0 < C) (hcN : N ≤ C)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * grad N (f t) ≤ A)
    (hi : Y5 N a ≤ C * Z5 N a) :
    ∀ t ∈ Icc 0 S, Y5 N (f t) ≤ C * Real.exp (2*A*t) * Z5 N (f t) ∧
      Z5 N a ≤ Real.exp ((A + 2*ν*(C * Real.exp (2*A*S)) ^ β) * t) * Z5 N (f t) := by
  have hN' := zero_lt_one.trans_le hN
  have hδ (u : ℝ) (ht : u ∈ Ioo 0 S) := hf.datum_at (Ioo_subset_Icc_self ht)
  have hflux (t : ℝ) (ht : t ∈ Ioo 0 S) {W : Mode → ℝ}
      (hw : W = w5 N ∨ W = v5 N) (hW : 0 ≤ energy W (f t)) :
      |F W (f t)| ≤ A/2 * energy W (f t) := by
    refine (wide_flux_bound hN hw (hδ t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hg t ht]) hW
  rw [← hf.initial] at hi ⊢
  refine Quotient.compare (Y:=fun t => Y5 N (f t)) (Z:=fun t => Z5 N (f t))
    (D:=fun t => D5 β N (f t)) (G:=fun t => G5 β N (f t))
    (M':=fun t => 2 * (F (w5 N) (f t) - ν * D5 β N (f t)))
    (H':=fun t => 2 * (F (v5 N) (f t) - ν * G5 β N (f t))) hb hn hA hC hcN
    (Y5_cont hf hb hu hN) (Z5_cont hf hb hu hN)
    (fun _ ht => Y5_deriv hf hb hu hN ht) (fun _ ht => Z5_deriv hf hb hu hN ht)
    ?_ ?_ (fun _ _ => Z5_nonneg hN _) ?_ ?_ hi
  · intro t ht
    have h : F (w5 N) (f t) ≤ A/2 * Y5 N (f t) :=
      (abs_le.mp (hflux t ht (Or.inl rfl) (Y5_nonneg hN _))).2
    linarith only [h]
  · intro t ht
    have h : -(A/2 * Z5 N (f t)) ≤ F (v5 N) (f t) :=
      (abs_le.mp (hflux t ht (Or.inr rfl) (Z5_nonneg hN _))).1
    linarith only [h]
  · intro t ht r hr
    have h := rapid_lift (hδ t ht).2 hN
    have h' := Quotient.dispersion hb hN' hr (Y_series h hN) (Z_series h hN)
      (D_series h hN hb hu) (G_series h hN hb hu)
    rwa [Y_lift hN,Z_lift hN,D_lift hN,G_lift hN] at h'
  · intro t ht r hr hy
    have h := rapid_lift (hδ t ht).2 hN
    rw [← Y_lift hN,← Z_lift hN] at hy
    rw [← G_lift hN,← Z_lift hN]
    exact Quotient.tangent hb hu hN' hr (Y_series h hN) (Z_series h hN)
      (G_series h hN hb hu) hy

theorem D5_compare (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    {M L : ℝ} (hM : 1 ≤ M) (hl : M ≤ L) :
    L^β * (Y5 M a - L * Z5 M a) ≤ D5 β M a := by
  rw [← Y_lift hM,← Z_lift hM,← D_lift hM]
  exact Floor.D_compare (rapid_lift ha hM) hb hu hM hl

theorem wide_upper (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {M A t : ℝ} (hM : 1 ≤ M) (ht : t ∈ Ioo 0 S)
    (hg : 1024 * grad M (f t) ≤ A) :
    ∃ d, HasDerivAt (fun s => Y5 M (f s)) d t ∧
      d ≤ A * Y5 M (f t) - 2 * ν * D5 β M (f t) := by
  refine ⟨_,Y5_deriv hf hb hu hM ht,?_⟩
  have h : F (w5 M) (f t) ≤ 512 * grad M (f t) * Y5 M (f t) :=
    (abs_le.mp (wide_flux_bound hM (Or.inl rfl)
      (hf.datum_at (Ioo_subset_Icc_self ht)))).2
  linarith only [h,mul_le_mul_of_nonneg_right hg (Y5_nonneg hM (f t))]

end DSQG.Cascade.Wide
