/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Flux.Estimate

/-!
# The critical cutoff flux inequality

A bound on the filtered Fourier gradient at all scales controls the
truncated energy flux. Its scale-dependent part multiplies precisely
the dissipation of the same truncated energy.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint

/-- The paired estimate yields a two-sided bound with constant 2048. -/
theorem abs_flux_bound {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 2 ≤ N)
    {a : Field} (ha : Datum a) {M B : ℝ}
    (hg : ∀ R : ℝ, 1 ≤ R → grad R a ≤ M + B * R^β) :
    |flux N a| ≤ 2048 * (M * Y N a + B * D β N a) := by
  obtain ⟨L, hs, hL⟩ := FluxData.charge_total ha.2 hg
    (ha.2.energy_series (w := fun k => cap N k ^ 2) (FluxData.cap_weight N))
    (ha.2.loss_series hb hu (w := fun k => cap N k ^ 2) (FluxData.cap_weight N))
  exact (FluxData.flux_by_charge hN ha hs).trans (mul_le_mul_of_nonneg_left hL (by norm_num))

/-- Upper bound used at a first contact with the envelope. -/
theorem flux_bound {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 2 ≤ N) {a : Field}
    (ha : Datum a) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hg : ∀ R : ℝ, 1 ≤ R → grad R a ≤ M + B * R^β) :
    flux N a ≤ 4096 * (M * Y N a + B * D β N a) := by
  have hy : 0 ≤ Y N a := tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hd : 0 ≤ D β N a := tsum_nonneg (fun k => mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg k) _)) (sq_nonneg _))
  have hn := add_nonneg (mul_nonneg hM hy) (mul_nonneg hB hd)
  exact (le_abs_self _).trans ((abs_flux_bound hb hu hN ha hg).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hn))

end DSQG.Endpoint
