/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Equation

@[expose] public section
noncomputable section
namespace DSQG

def adv (a b : Field) (k : Mode) : ℂ := ∑' p, interaction a b k p

def rhs (β ν : ℝ) (a : Field) (k : Mode) : ℂ :=
  adv a a k - (decayRate β ν k : ℂ) * a k

def pair (x y : ℂ) : ℝ := (star x * y).re

def energy (w : Mode → ℝ) (a : Field) : ℝ := ∑' k, w k * ‖a k‖^2

def weight (m : ℕ) (k : Mode) : ℝ := (1 + radius k)^m

def sob (m : ℕ) (a : Field) : ℝ := energy (fun k => weight m k ^ 2) a

def mass (a : Field) : ℝ := energy (fun _ => 1) a

def ham (a : Field) : ℝ := energy (fun k => (radius k)⁻¹) a

def inBox (n : ℕ) (k : Mode) : Prop := |k.1| ≤ (n : ℤ) ∧ |k.2| ≤ (n : ℤ)

instance (n : ℕ) (k : Mode) : Decidable (inBox n k) := by
  unfold inBox
  infer_instance

def cut (n : ℕ) (a : Field) : Field := fun k => if inBox n k then a k else 0

structure Galerkin (β ν : ℝ) (a : Field) (n : ℕ) (f : History) (S : ℝ) : Prop where
  pos : 0 < S
  initial : f 0 = cut n a
  reality : ∀ t ∈ Set.Icc 0 S, RealMeanZero (f t)
  support : ∀ t ∈ Set.Icc 0 S, cut n (f t) = f t
  ode : ∀ t ∈ Set.Icc 0 S, ∀ k, HasDerivWithinAt (fun s => f s k)
    (cut n (rhs β ν (f t)) k) (Set.Icc 0 S) t

end DSQG
