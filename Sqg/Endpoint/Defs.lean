/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Balances

/-! # Truncated moments at the critical exponent -/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint

def cap (N : ℝ) (k : Mode) : ℝ := (max 1 (min (radius k) N))^5 - 1

def Y (N : ℝ) (a : Field) : ℝ := energy (fun k => cap N k ^ 2) a

def D (β N : ℝ) (a : Field) : ℝ :=
  energy (fun k => cap N k ^ 2 * radius k ^ β) a

def flux (N : ℝ) (a : Field) : ℝ :=
  ∑' k, cap N k ^ 2 * pair (a k) (adv a a k)

def kernel (R : ℝ) (p : Mode) : ℝ := min (radius p) (R^2 / radius p)

def grad (R : ℝ) (a : Field) : ℝ := ∑' p, kernel R p * ‖a p‖

def scale (j : ℕ) : ℝ := (2 : ℝ)^j

def level (β B R : ℝ) : ℝ := (B * R^3 * R^β)^2

def Envelope (β B : ℝ) (a : Field) : Prop :=
  ∀ j : ℕ, Y (scale j) a ≤ level β B (scale j)

def StrictEnvelope (β B : ℝ) (a : Field) : Prop :=
  ∀ j : ℕ, Y (scale j) a < level β B (scale j)

end DSQG.Endpoint
