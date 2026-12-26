/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Logarithm
public import Sqg.Fourier.Applications
public import Sqg.Endpoint.ExampleCritical

/-! # Statements on the classical periodic PDE

All Fourier coefficients in these statements are integrals of the
real scalar on the periodic cell.
-/
@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology

variable {β ν T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath}

theorem ClassicalFiniteMaximal.spectral_floor (hf : ClassicalFiniteMaximal β ν φ θ T)
    (ha : SmoothDatum φ) (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Ico (T/2) T, ν * (Endpoint.scale j)^β * (T-t) ≤ 256 →
      Floor.amplitude ν * Cascade.normScale β (Endpoint.scale j) ≤
        Floor.U (Endpoint.scale j) (coeff (θ t)) := by
  obtain ⟨j₀,h⟩ := Floor.eventually_ready hb hn hf.1 (coeff φ)
  exact ⟨j₀,fun j hj t ht => Floor.pointwise
    (hf.toSpectral ha (by linarith only [hb]) hu) hb hu hn j (h j hj) ht⟩

theorem ClassicalFiniteMaximal.log_rate (hf : ClassicalFiniteMaximal β ν φ θ T)
    (ha : SmoothDatum φ) (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∀ᶠ t in 𝓝[<] T, Floor.amplitude ν / (64 * Real.log 2) * Real.log (1 / (T-t)) ≤
      Cascade.critical β (coeff (θ t)) :=
  Floor.log_rate (hf.toSpectral ha (by linarith only [hb]) hu) hb hu hn

theorem ClassicalFiniteMaximal.log_divergence (hf : ClassicalFiniteMaximal β ν φ θ T)
    (ha : SmoothDatum φ) (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    Tendsto (fun t => Floor.weightedCritical β (coeff (θ t))) (𝓝[<] T) atTop :=
  Floor.weighted_tendsto (hf.toSpectral ha (by linarith only [hb]) hu) hb hu hn

theorem ClassicalFiniteMaximal.terminal (hf : ClassicalFiniteMaximal β ν φ θ T)
    (ha : SmoothDatum φ) (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ b : Field, RealMeanZero b ∧ Summable (fun k => ‖b k‖^2) ∧ mass b ≤ mass (coeff φ) ∧
      (∀ k, Tendsto (fun t => coeff (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
      Tendsto (fun t => ham (coeff (θ t) - b)) (𝓝[<] T) (𝓝 0) ∧
      (∀ᶠ j : ℕ in atTop, Floor.amplitude ν * Cascade.normScale β (Endpoint.scale j) ≤
        Floor.U (Endpoint.scale j) b) ∧
      ¬ Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖b k‖^2) := by
  have h := hf.toSpectral ha (by linarith only [hb]) hu
  obtain ⟨b,hr,hs,hm,ht,hd,hl,-⟩ := Floor.terminal h hb hu hn
  exact ⟨b,hr,hs,hm,ht,hd,hl,Floor.terminal_weight h hb hu hn ht⟩

theorem SmoothDatum.global_of_critical (ha : SmoothDatum φ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) {B L : ℝ}
    (hi : Endpoint.Admissible β ν B L (coeff φ)) :
    ∃ θ, ClassicalGlobal β ν φ θ := by
  obtain ⟨f,hf,-⟩ := Endpoint.global_of_critical hb hu hn ha.toDatum hi
  have h := hf.toClassical ha.toDatum hb hu
  rw [ha.scalar_coeff] at h
  exact ⟨_,h⟩

private theorem generated {a : Field} {f : History}
    (hf : Solves β ν a f 1) {k : Mode} (hk : a k = 0) (hn : adv a a k ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t k ≠ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioc 0 1 by simp)).mp
      ((hf.mode_deriv 0 (left_mem_Icc.mpr zero_le_one) k).mono Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one,hf.initial,rhs,hk,mul_zero,sub_zero] at h
  filter_upwards [h.eventually (isOpen_ne.mem_nhds hn)] with t ht
  intro hx
  exact ht (by simp [slope_def_module,hf.initial,hk,hx])

/-- The same low modes and admissibility parameters allow arbitrarily
large high-frequency critical Sobolev tails. An initially absent mixed
mode is created by the actual solution. -/
theorem large_critical_global (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ (m L : ℝ) (n : ℤ), M < m ∧ 1 ≤ L ∧ 2 ≤ n ∧
      ∀ R H : ℝ, 1 ≤ R → 0 < H → ∃ φ : Point → ℝ,
        SmoothDatum φ ∧ Endpoint.Admissible β ν B L (coeff φ) ∧
        (∀ N A, ¬ InBasin β ν N A (coeff φ)) ∧ coeff φ (1,0) = m ∧
        M^2 < mass (coeff φ) ∧ 2*m < φ 0 ∧ H^2 < Endpoint.criticalTail β R (coeff φ) ∧
        coeff φ (1,n) = 0 ∧ ∃ θ, ClassicalGlobal β ν φ θ ∧
          (∀ᶠ t in 𝓝[>] (0:ℝ), coeff (θ t) (1,n) ≠ 0) := by
  obtain ⟨B,hB,h⟩ := Endpoint.critical_examples hb hu hn
  refine ⟨B,hB,fun M hM => ?_⟩
  obtain ⟨m,L,n,hm,hL,hn',hh⟩ := h M hM
  refine ⟨m,L,n,hm,hL,hn', fun R H hR hH => ?_⟩
  obtain ⟨a,ha,hi,ho,he,hM',hs,ht,-,hz,hadv⟩ := hh R H hR hH
  obtain ⟨f,hf,-⟩ := Endpoint.global_of_critical hb hu hn ha hi
  refine ⟨scalar a,ha.toSmoothDatum,?_⟩
  rw [ha.coeff_scalar]
  refine ⟨hi,ho,he,hM',hs,ht,hz,_,hf.toClassical ha hb hu,?_⟩
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hw,generated (hf 1 one_pos).1 hz hadv] with t hmem hs'
  simpa only [((hf 1 one_pos).1.datum_at (Ioo_subset_Icc_self hmem)).coeff_scalar] using hs'

end DSQG
