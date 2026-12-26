/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Neighborhood
public import Sqg.Fourier.Scaling
public import Sqg.Examples

/-!
# Physical applications

The first result includes the unperturbed reference datum. The second
exhibits unbounded initial amplitudes and an initially absent mode that
becomes nonzero immediately. The coefficients here are integrals of the
actual scalar field.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Filter Set Topology

theorem SmoothDatum.classical_of_helmholtz {v : Point → ℝ} (hv : SmoothDatum v)
    (he : UnitHelmholtz v) {β ν : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ θ, ClassicalGlobal β ν v θ := by
  obtain ⟨ε,_,hh⟩ := hv.classical_neighborhood he hb hu hn
    (derivativeEnergy 5 (fun x => v x - v x))
  exact hh v hv (by simpa [variance,cellMean] using sq_nonneg ε) le_rfl

theorem arbitrarily_large_classical_global {β ν M : ℝ}
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 0 < M) :
    ∃ (φ : Point → ℝ) (θ : PhysicalPath), SmoothDatum φ ∧ ClassicalGlobal β ν φ θ ∧
      (∃ x ∈ Square.cell, M < |φ x|) ∧
      coeff φ (1,2) = 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), coeff (θ t) (1,2) ≠ 0 := by
  obtain ⟨a,_,_,ha,_,hbig,_,hzero,f,hf,hnew,_⟩ := arbitrarily_large_global hb hu hn hM
  refine ⟨_,_,ha.toSmoothDatum,hf.toClassical ha hb hu,?_,?_,?_⟩
  · by_contra! hs
    have hh : ∀ z ∈ Square.cell, ‖scalar a z‖ ≤ M := by
      simpa only [Real.norm_eq_abs] using hs
    have h := norm_coeff_le hh (1,0)
    rw [ha.coeff_scalar] at h
    exact hbig.not_ge h
  · rw [ha.coeff_scalar,hzero]
  · filter_upwards [self_mem_nhdsWithin,hnew] with t ht ht'
    have ht0 : 0 < t := ht
    have hd := (hf t ht0).1.datum_at (right_mem_Icc.mpr ht0.le)
    simpa only [hd.coeff_scalar] using ht'

end DSQG
