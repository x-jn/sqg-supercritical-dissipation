/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Time
public import Sqg.Synthesis.Cylinder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Space-time smoothness of the reconstructed solution

The Fourier definition of a solution only asks for one time derivative of
each mode. The equation gives every mixed derivative on the entire closed
time interval, with derivatives within the interval at both endpoints.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set
open scoped ContDiff

variable {a : Field} {f g : History} {β ν S : ℝ}

namespace SmoothLift

theorem Generated.smooth (hg : Generated f g) (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) : ContDiffOn ℝ ∞ (lift g) (cylinder S) := by
  have hdom : UniqueDiffOn ℝ (cylinder S) := (uniqueDiffOn_Icc hf.pos).prod uniqueDiffOn_univ
  rw [contDiffOn_infty]
  intro n
  induction n generalizing g with
  | zero =>
    obtain ⟨h, hh, dh⟩ := hg.derivative hf hb hu
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (hasFDerivWithinAt_lift (hg.rapid hf.rapid) (hh.rapid hf.rapid)
      dh hz).continuousWithinAt
  | succ n ih =>
    obtain ⟨h, hh, dh⟩ := hg.derivative hf hb hu
    have rg := hg.rapid hf.rapid
    have rh := hh.rapid hf.rapid
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hdom]
    refine ⟨fun e => by simp at e, liftD g h, contDiffOn_clm_apply.mpr ?_,
      fun _ hz => hasFDerivWithinAt_lift rg rh dh hz⟩
    intro v
    have h₁ := (ih hg.dx).mul (contDiffOn_const (c := (v.2.1 : ℂ)))
    have h₂ := (ih hg.dy).mul (contDiffOn_const (c := (v.2.2 : ℂ)))
    have h₃ := (ih hh).mul (contDiffOn_const (c := (v.1 : ℂ)))
    refine ((h₁.add h₂).add h₃).congr fun z hz => ?_
    exact liftD_apply (z := z) (g := g) (h := h) (rg.atTime hz.1) (rh.atTime hz.1) v

theorem Generated.smooth_real (hg : Generated f g) (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => scalar (g z.1) z.2) (cylinder S) :=
  Complex.reCLM.contDiff.comp_contDiffOn (hg.smooth hf hb hu)

end SmoothLift

open SmoothLift

theorem Solves.scalar_smooth (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => scalar (f z.1) z.2)
      (Icc 0 S ×ˢ (univ : Set Point)) :=
  (Generated.base (f := f)).smooth_real hf hb hu

theorem Solves.potential_smooth (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => scalar (potential (f z.1)) z.2)
      (Icc 0 S ×ˢ (univ : Set Point)) :=
  (Generated.base (f := f)).potential.smooth_real hf hb hu

theorem Solves.flow_smooth (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => flow (f z.1) z.2)
      (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hg := (Generated.base (f := f)).potential
  exact (hg.dy.neg.smooth_real hf hb hu).prodMk (hg.dx.smooth_real hf hb hu)

theorem Solves.diss_smooth (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => scalar (diss β (f z.1)) z.2)
      (Icc 0 S ×ˢ (univ : Set Point)) :=
  ((Generated.base (f := f)).diss hb hu).smooth_real hf hb hu

/-- All genuine time derivatives of the Fourier coefficients, including
the one-sided derivatives, are uniformly rapidly decreasing. -/
theorem Solves.time_derivatives_rapid (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (n : ℕ) :
    UniformRapid (fun t k => iteratedDerivWithin n (fun s => f s k) (Icc 0 S) t) S := by
  have hex : ∃ h : History, Generated f h ∧ ∀ t ∈ Icc 0 S, ∀ k,
      iteratedDerivWithin n (fun s => f s k) (Icc 0 S) t = h t k := by
    induction n with
    | zero => exact ⟨f, .base, fun _ _ _ => by rw [iteratedDerivWithin_zero]⟩
    | succ n ih =>
      obtain ⟨h, hh, he⟩ := ih
      obtain ⟨g, hg, hd⟩ := hh.derivative hf hb hu
      refine ⟨g, hg, fun t ht k => ?_⟩
      rw [iteratedDerivWithin_succ]
      apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc hf.pos t ht)
      exact (hd t ht k).congr_of_mem (fun y hy => he y hy k) ht
  obtain ⟨h, hh, he⟩ := hex
  intro m
  obtain ⟨u, h₁, h₂⟩ := hh.rapid hf.rapid m
  refine ⟨u, h₁, fun t ht k => ?_⟩
  change (1 + radius k)^m * ‖iteratedDerivWithin n (fun s => f s k) (Icc 0 S) t‖ ≤ u k
  rw [he t ht k]
  exact h₂ t ht k

end DSQG
