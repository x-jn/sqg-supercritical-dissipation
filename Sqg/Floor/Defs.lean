/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Concentration
public import Sqg.Cascade.Quotient
public import Sqg.Cascade.Summation

/-! # Floor estimates at all large scales and all late times -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Cascade

/-- The mass in a truncated Hamiltonian, multiplied by the cutoff. -/
def U (M : ℝ) (a : Field) := M * Z M a

def omega (β N M : ℝ) := Real.sqrt (M * normScale β N)

def rate (β ν N M : ℝ) := ν * omega β N M

def comparison (β N M : ℝ) := (4 * omega β N M) ^ β⁻¹

def allowance (β ν N : ℝ) := capLevel β ν N / 128

def factor : ℝ := Real.exp (512 + 131072 * Real.exp 1024)

def amplitude (ν : ℝ) := small ν / 128 / factor

/-- The two restrictions on the entry scale use only the initial mass,
the endpoint time and the equation parameters. -/
def Ready (β ν T N : ℝ) (a : Field) : Prop :=
  512 / rate β ν N 1 ≤ T/2 ∧ mass a ≤ allowance β ν N

end DSQG.Floor
