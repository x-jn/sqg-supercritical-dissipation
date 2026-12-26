/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Maximum
public import Sqg.Fourier.Inversion
public import Sqg.Local

/-! # Sign reversal in a reflection and comparison on a periodic half strip -/

@[expose] public section
noncomputable section
namespace DSQG.North

open Set

def flip (k : Mode) : Mode := (k.1, -k.2)
def reflect (x : Point) : Point := (x.1, -x.2)
def anti (a : Field) : Prop := ∀ k, a (flip k) = -a k
def strip (x : Point) : Prop := x.2 ∈ Icc (0 : ℝ) Real.pi

/-- A comparison statement for both signs, including a stationary zero barrier. -/
def Barrier : Prop :=
  ∀ {β ν S : ℝ} {a : Field} {f : History},
  Solves β ν a f S → 0 < β → β ≤ 1 → 0 < ν → anti a →
  ∀ (σ : ℝ) (B B' : ℝ → ℝ),
    (∀ t ∈ Icc 0 S, HasDerivWithinAt B (B' t) (Icc 0 S) t) →
    (∀ x, strip x → σ * scalar a x ≤ B 0 * Real.sin x.2) →
    (∀ t ∈ Icc 0 S, ∀ x : Point, x.2 ∈ Ioo (0 : ℝ) Real.pi →
      -(flow (f t) x).2 * B t * Real.cos x.2 ≤ (B' t + ν * B t) * Real.sin x.2) →
    ∀ t ∈ Icc 0 S, ∀ x, strip x → σ * scalar (f t) x ≤ B t * Real.sin x.2

end DSQG.North
