/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cancellation

/-!
# Directed transfer in closed triads

A pair (p,q) determines the signed third mode -(p+q).  The two larger
modes share a charge.  It vanishes for collinear modes, coincident
radii and backward phases.  Only the smallest input carries an
unnormalized Fourier amplitude.
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

def third (p q : Mode) : Mode := -(p + q)

def phase (a : Field) (p q : Mode) : ℝ := (a p * a q * a (third p q)).re

def W (x : ℝ) : ℝ := (1+x)^6

def determinant (x y z : ℝ) : ℝ :=
  W z * (x⁻¹ - y⁻¹) + W x * (y⁻¹ - z⁻¹) + W y * (z⁻¹ - x⁻¹)

def raw (a : Field) (p q : Mode) : ℝ :=
  W (radius (third p q)) * (wedge p q / radius p) * phase a p q

def block (a : Field) (p q : Mode) : ℝ :=
  determinant (radius p) (radius q) (radius (third p q)) *
    (wedge p q * phase a p q)

def first (p q : Mode) : Prop :=
  0 < radius p ∧ radius p < radius q ∧ radius p < radius (third p q)

instance (p q : Mode) : Decidable (first p q) := by unfold first; infer_instance

def split (a : Field) (p q : Mode) : ℝ :=
  if first p q then block a p q else 0

def modeEnergy (a : Field) (q : Mode) : ℝ := weight 3 q ^ 2 * ‖a q‖^2

def work (a : Field) : ℝ :=
  ∑' k, weight 3 k ^ 2 * pair (a k) (adv a a k)

/-- Geometry times forward real part. Values with zero Fourier coefficient
give zero charge, in agreement with the explicit definition by cases. -/
def kernel (x y z d b c : ℝ) : ℝ :=
  if 0 < x ∧ x < y ∧ x < z ∧ 0 < b ∧ 0 < c then
    24 * ((min y z - x) / min y z) *
      (max 0 ((z-y)*d) / (x * max y z * b * c))
  else 0

def charge (a : Field) (p q : Mode) : ℝ :=
  kernel (radius p) (radius q) (radius (third p q))
    (wedge p q * phase a p q) ‖a q‖ ‖a (third p q)‖

def row (a : Field) (q : Mode) : ℝ := ∑' p, charge a p q

def highRow (a : Field) (N : ℝ) (q : Mode) : ℝ :=
  ∑' p, if N < radius p then charge a p q else 0

/-- The threshold includes the dissipation rate. No differentiability of
the phase at a zero of a Fourier coefficient is assumed. -/
def DirectedLoss (β ν T : ℝ) (f : History) : Prop :=
  ∀ N s c : ℝ, s < T → c < 1 →
    ∃ t ∈ Set.Ioo (max 0 s) T, ∃ q : Mode, N < radius q ∧
      ν * radius q ^ β + c / (T-t) < highRow (f t) N q

end DSQG.Directed
