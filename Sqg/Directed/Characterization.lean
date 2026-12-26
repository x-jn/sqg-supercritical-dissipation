/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Net
public import Sqg.Fourier.Lifespan

/-! # Characterizing a first failure along a smooth trajectory -/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set

variable {a : Field} {f : History} {β ν T : ℝ}

/-- No smooth extension can have unbounded rows. This estimate is
uniform in the tested mode as well as the cutoff. -/
theorem extension_bound (hf : Solves β ν a f T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T, ∀ N q, signedHigh (f t) N q ≤ D := by
  obtain ⟨b,hb,hu⟩ := hf.rapid 1
  refine ⟨max 0 (24 * ∑' k, b k),le_max_left _ _,?_⟩
  intro t ht N q
  have hr := (hf.datum_at ht).2
  have hsu := (hb.hasSum.mul_left (24 : ℝ))
  refine (signedHigh_le hr N q).trans (le_trans ?_ (le_max_right _ _))
  refine ((highRow_summable hr N q).tsum_le_tsum (fun p => ?_) hsu.summable).trans
    hsu.tsum_eq.le
  have hu1 := hu t ht p
  rw [pow_one] at hu1
  have hq : charge (f t) p q ≤ 24 * b p :=
    (charge_le _ _ _).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _)).trans hu1) (by norm_num))
  split
  · exact hq
  · exact (charge_nonneg _ _ _).trans hq

theorem spectral_iff (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    FiniteMaximal β ν a f T ↔ 0 < T ∧
      (∀ S, 0 < S → S < T → Solves β ν a f S) ∧ Simultaneous β ν T (mass a) f := by
  refine ⟨fun h => ⟨h.1,h.2.1,simultaneous h hb hu hn⟩,?_⟩
  rintro ⟨ht,hs,h⟩
  refine ⟨ht,hs,?_⟩
  intro S g hg
  have hst : S < T := by
    by_contra! he
    have hext := hg.shorten ht he
    obtain ⟨D,hD,hbnd⟩ := extension_bound hext
    obtain ⟨t,hv,hcut⟩ := h 0 0 (lowBudget 0 (mass a) + D) ht zero_lt_one
    have hp := (max_lt_iff.mp hv.1).1
    obtain ⟨q,_,_,hq⟩ := hcut 0 D hD (by rw [zero_div, add_zero])
    have heq := (hs t hp hv.2).unique hb hu hn _ (hext.shorten hp hv.2.le) ⟨hp.le,le_rfl⟩
    have hq' := hbnd t ⟨hp.le,hv.2.le⟩ 0 q
    rw [heq] at hq'
    exact (not_le.mpr hq) (hq'.trans (le_add_of_nonneg_left
      (mul_nonneg hn.le (Real.rpow_nonneg (radius_nonneg _) _))))
  exact ⟨hst,(hs S hg.pos hst).unique hb hu hn g hg⟩

theorem physical_iff {φ : Point → ℝ} {θ : PhysicalPath}
    (ha : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ClassicalFiniteMaximal β ν φ θ T ↔ 0 < T ∧
      (∀ S, 0 < S → S < T → ClassicalSolves β ν φ θ S) ∧
      Simultaneous β ν T (mass (coeff φ)) (fun t => coeff (θ t)) := by
  refine ⟨fun h => ⟨h.1,h.2.1,physical_simultaneous h ha hb hu hn⟩,?_⟩
  rintro ⟨ht,hs,h⟩
  have hf : FiniteMaximal β ν (coeff φ) (fun t => coeff (θ t)) T :=
    (spectral_iff hb hu hn).mpr ⟨ht,fun S hS hst => (hs S hS hst).toSpectral hb,h⟩
  refine ⟨ht,hs,?_⟩
  intro S ψ hψ
  have hst := (hf.2.2 S _ (hψ.toSpectral hb)).1
  exact ⟨hst,(hs S hψ.pos hst).unique hb hu hn hψ⟩

end DSQG.Directed
