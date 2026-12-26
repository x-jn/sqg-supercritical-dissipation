/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Classical unforced dissipative SQG in periodic Fourier coordinates
Period 2π. Positive phase for synthesis. Uniform bounds on closed intervals.
-/

@[expose] public section

noncomputable section
namespace DSQG
abbrev Mode := ℤ × ℤ
abbrev Field := Mode → ℂ
abbrev History := ℝ → Field

def radius (k : Mode) : ℝ := Real.sqrt ((k.1 : ℝ)^2 + (k.2 : ℝ)^2)
def wedge (p q : Mode) : ℝ := (p.1 : ℝ) * (q.2 : ℝ) - (p.2 : ℝ) * (q.1 : ℝ)

/-- Multiplier of minus the transport term with p supplying the velocity.
The quotient at p = 0 implements the zero multiplier convention. -/
def coupling (p q : Mode) : ℝ := wedge p q / radius p

def interaction (a b : Field) (k p : Mode) : ℂ :=
  (coupling p (k - p) : ℂ) * a p * b (k - p)

def decayRate (β ν : ℝ) (k : Mode) : ℝ := ν * radius k ^ β

def RealMeanZero (a : Field) : Prop :=
  a 0 = 0 ∧ ∀ k, a (-k) = star (a k)

def Rapid (a : Field) : Prop :=
  ∀ m : ℕ, Summable (fun k => (1 + radius k)^m * ‖a k‖)

def Datum (a : Field) : Prop := RealMeanZero a ∧ Rapid a

def UniformRapid (f : History) (S : ℝ) : Prop :=
  ∀ m : ℕ, ∃ b : Mode → ℝ, Summable b ∧
    ∀ t ∈ Set.Icc 0 S, ∀ k, (1 + radius k)^m * ‖f t k‖ ≤ b k

/-- No divergent convolution is assigned a value. -/
def ModeEquation (β ν : ℝ) (f : History) (S t : ℝ) (k : Mode) : Prop :=
  ∃ z : ℂ, HasSum (interaction (f t) (f t) k) z ∧
    HasDerivWithinAt (fun s => f s k)
      (z - (decayRate β ν k : ℂ) * f t k) (Set.Icc 0 S) t

structure Solves (β ν : ℝ) (a : Field) (f : History) (S : ℝ) : Prop where
  pos : 0 < S
  initial : f 0 = a
  reality : ∀ t ∈ Set.Icc 0 S, RealMeanZero (f t)
  rapid : UniformRapid f S
  equation : ∀ t ∈ Set.Icc 0 S, ∀ k, ModeEquation β ν f S t k

def UniqueThrough (β ν : ℝ) (a : Field) (f : History) (S : ℝ) : Prop :=
  ∀ g : History, Solves β ν a g S → Set.EqOn g f (Set.Icc 0 S)

def LocalTheory (β ν : ℝ) : Prop :=
  ∀ a, Datum a → ∃ S f, Solves β ν a f S ∧ UniqueThrough β ν a f S

/-- The last clause rules out extensions even at the exact endpoint. -/
def FiniteMaximal (β ν : ℝ) (a : Field) (f : History) (T : ℝ) : Prop :=
  0 < T ∧ (∀ S, 0 < S → S < T → Solves β ν a f S) ∧
    ∀ S g, Solves β ν a g S → S < T ∧ Set.EqOn g f (Set.Icc 0 S)

def Global (β ν : ℝ) (a : Field) (f : History) : Prop :=
  ∀ S, 0 < S → Solves β ν a f S ∧ UniqueThrough β ν a f S

def GoalA (β ν : ℝ) : Prop := ∃ a, Datum a ∧ ∃ T f, FiniteMaximal β ν a f T

def GoalB (β ν : ℝ) : Prop := ∀ a, Datum a → ∃ f, Global β ν a f

def target : ℝ := 3 / 4

def ProblemA : Prop := ∀ ν : ℝ, 0 < ν → GoalA target ν

def ProblemB : Prop := ∀ ν : ℝ, 0 < ν → GoalB target ν

end DSQG
