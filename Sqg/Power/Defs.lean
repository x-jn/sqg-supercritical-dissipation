/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
public import Sqg.Endpoint.Defs

/-! # Spectral moments adapted to every fixed positive exponent -/
@[expose] public section
noncomputable section
namespace DSQG.Power

def w (β N : ℝ) (k : Mode) : ℝ := (min (radius k) N) ^ (4-β)

def v (β N : ℝ) (k : Mode) : ℝ := w β N k / max (radius k) N

def Y (β N : ℝ) (a : Field) := energy (w β N) a

def Z (β N : ℝ) (a : Field) := energy (v β N) a

def U (β N : ℝ) (a : Field) := N * Z β N a

def D (β N : ℝ) (a : Field) :=
  energy (fun k => w β N k * radius k ^ β) a

def G (β N : ℝ) (a : Field) :=
  energy (fun k => v β N k * radius k ^ β) a

def gap (β : ℝ) := ((2:ℝ)^β - 1) / 2

def width (β : ℝ) := 256 / (gap β)^2

def size (β ν : ℝ) := ν * (gap β)^4 / 2^40

def level (β ν N : ℝ) := (size β ν)^2 * N^β

def omega (β N M : ℝ) := Real.sqrt (M^β * N^β)

def rate (β ν N M : ℝ) := ν * omega β N M

def stepRadius (β : ℝ) := (4 + 4/β) ^ β⁻¹

def comparison (β N M : ℝ) := ((4 + 4/β)*omega β N M) ^ β⁻¹

def allowance (β ν N : ℝ) := level β ν N / (16 * stepRadius β)

def factor (β : ℝ) :=
  Real.exp (2*width β + 4*width β*64*(4 + 4/β)*Real.exp (4*width β))

def amplitude (β ν : ℝ) := (size β ν)^2 / (16 * stepRadius β) / factor β

end DSQG.Power
