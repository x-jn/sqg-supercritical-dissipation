/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Classical
public import Sqg.Synthesis.Joint

/-!
# Classical lifespan statements are equivalent to their Fourier versions

The two transformations agree on the common time interval. The proof
quantifies over every closed competitor and therefore transfers both
uniqueness and nonextension at the exact lifespan.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set

variable {β ν S T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath} {a : Field} {f : History}

private theorem datum_in_history (hf : Solves β ν a f S) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Datum (f t) := ⟨hf.reality t ht,hf.rapid.atTime ht⟩

theorem Solves.toClassical (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ClassicalSolves β ν (scalar a) (fun t => scalar (f t)) S where
  pos := hf.pos
  initial := congrArg scalar hf.initial
  mean_zero := by
    rw [← hf.initial]
    exact (datum_in_history hf (left_mem_Icc.mpr hf.pos.le)).cellMean_scalar
  smooth := hf.scalar_smooth hb hu
  periodic _ ht := (datum_in_history hf ht).2.periodic
  equation t ht x := by
    show HasDerivWithinAt (fun s => scalar (f s) x)
      (physicalRhs β ν (scalar (f t)) x) (Icc 0 S) t
    rw [physicalRhs,(datum_in_history hf ht).coeff_scalar]
    exact hf.transport hb hu ht x

theorem SmoothDatum.closed_solves_iff (ha : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) :
    (∃ θ, ClassicalSolves β ν φ θ S) ↔ ∃ f, Solves β ν (coeff φ) f S := by
  constructor
  · rintro ⟨θ,hθ⟩
    exact ⟨_,hθ.toSpectral hb⟩
  · rintro ⟨f,hf⟩
    have h := hf.toClassical hb hu
    rw [ha.scalar_coeff] at h
    exact ⟨_,h⟩

def ClassicalFiniteMaximal (β ν : ℝ) (φ : Point → ℝ) (θ : PhysicalPath) (T : ℝ) : Prop :=
  0 < T ∧ (∀ S, 0 < S → S < T → ClassicalSolves β ν φ θ S) ∧
    ∀ S ψ, ClassicalSolves β ν φ ψ S → S < T ∧ EqOn ψ θ (Icc 0 S)

def ClassicalGlobal (β ν : ℝ) (φ : Point → ℝ) (θ : PhysicalPath) : Prop :=
  ∀ S, 0 < S → ClassicalSolves β ν φ θ S ∧
    ∀ ψ, ClassicalSolves β ν φ ψ S → EqOn ψ θ (Icc 0 S)

def ClassicalGoalA (β ν : ℝ) : Prop :=
  ∃ φ, SmoothDatum φ ∧ ∃ T θ, ClassicalFiniteMaximal β ν φ θ T

def ClassicalGoalB (β ν : ℝ) : Prop :=
  ∀ φ, SmoothDatum φ → ∃ θ, ClassicalGlobal β ν φ θ

theorem FiniteMaximal.toClassical (hf : FiniteMaximal β ν a f T)
    (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) :
    ClassicalFiniteMaximal β ν (scalar a) (fun t => scalar (f t)) T := by
  refine ⟨hf.1,fun s hs hst => (hf.2.1 s hs hst).toClassical hb hu,?_⟩
  intro s ψ hψ
  have hg := hψ.toSpectral hb
  rw [ha.coeff_scalar] at hg
  obtain ⟨hlt,he⟩ := hf.2.2 s _ hg
  refine ⟨hlt,fun t ht => ?_⟩
  exact (hψ.slice hb ht).scalar_coeff.symm.trans (congrArg scalar (he ht))

theorem ClassicalFiniteMaximal.toSpectral (hθ : ClassicalFiniteMaximal β ν φ θ T)
    (ha : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) :
    FiniteMaximal β ν (coeff φ) (fun t => coeff (θ t)) T := by
  refine ⟨hθ.1,fun s hs hst => (hθ.2.1 s hs hst).toSpectral hb,?_⟩
  intro s g hg
  have hψ := hg.toClassical hb hu
  rw [ha.scalar_coeff] at hψ
  obtain ⟨hlt,he⟩ := hθ.2.2 s _ hψ
  refine ⟨hlt,fun t ht => ?_⟩
  exact (datum_in_history hg ht).coeff_scalar.symm.trans (congrArg coeff (he ht))

theorem Global.toClassical (hf : Global β ν a f) (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) :
    ClassicalGlobal β ν (scalar a) (fun t => scalar (f t)) := by
  intro s hs
  refine ⟨(hf s hs).1.toClassical hb hu,?_⟩
  intro ψ hψ t ht
  have hg := hψ.toSpectral hb
  rw [ha.coeff_scalar] at hg
  exact (hψ.slice hb ht).scalar_coeff.symm.trans (congrArg scalar ((hf s hs).2 _ hg ht))

theorem ClassicalGlobal.toSpectral (hθ : ClassicalGlobal β ν φ θ)
    (ha : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) :
    Global β ν (coeff φ) (fun t => coeff (θ t)) := by
  intro s hs
  refine ⟨(hθ s hs).1.toSpectral hb,?_⟩
  intro g hg t ht
  have hψ := hg.toClassical hb hu
  rw [ha.scalar_coeff] at hψ
  exact (datum_in_history hg ht).coeff_scalar.symm.trans (congrArg coeff ((hθ s hs).2 _ hψ ht))

theorem goalA_iff_classical (hb : 0 < β) (hu : β ≤ 1) :
    GoalA β ν ↔ ClassicalGoalA β ν := by
  constructor
  · rintro ⟨a,ha,T,f,hf⟩
    exact ⟨_,ha.toSmoothDatum,T,_,hf.toClassical ha hb hu⟩
  · rintro ⟨φ,hφ,T,θ,hθ⟩
    exact ⟨_,hφ.toDatum,T,_,hθ.toSpectral hφ hb hu⟩

theorem goalB_iff_classical (hb : 0 < β) (hu : β ≤ 1) :
    GoalB β ν ↔ ClassicalGoalB β ν := by
  constructor
  · intro h φ hφ
    obtain ⟨f,hf⟩ := h _ hφ.toDatum
    have hθ := hf.toClassical hφ.toDatum hb hu
    rw [hφ.scalar_coeff] at hθ
    exact ⟨_,hθ⟩
  · intro h a ha
    obtain ⟨θ,hθ⟩ := h _ ha.toSmoothDatum
    have hf := hθ.toSpectral ha.toSmoothDatum hb hu
    rw [ha.coeff_scalar] at hf
    exact ⟨_,hf⟩

end DSQG
