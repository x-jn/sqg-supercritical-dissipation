/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The compressive affine sheet in logarithmic radius

For y > 0 put t = log y. The scalar is -x y f(t), the stream is -x y g(t).
V z t is the three-dimensional radial harmonic extension of f at radius exp t.
All one-variable derivatives in the definitions below act on t.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set
open scoped FourierTransform

abbrev RFun := ℝ → ℝ
abbrev Lift := ℝ → RFun

/-- Energy density in the logarithmic variable. -/
def den (f : RFun) (t : ℝ) : ℝ := deriv f t ^ 2 / f t

/-- First variation of the density, before integration. -/
def lin (f h : RFun) (t : ℝ) : ℝ :=
  2 * (deriv f t / f t) * deriv h t - (deriv f t / f t)^2 * h t

def heatDen (V : Lift) (z t : ℝ) : ℝ := den (V z) t

/-- The density with the three-dimensional radial volume factor removed. -/
def radDen (V : Lift) (z t : ℝ) : ℝ := Real.exp (-2*t) * heatDen V z t

def law (c : ℝ) (f g : RFun) (t : ℝ) : ℝ :=
  (1+c)*f t + (c - g t)*deriv f t + deriv g t*f t

def jump (β : ℝ) (V : Lift) (z t : ℝ) : ℝ :=
  (V 0 t - V z t) * z ^ (-(1 + β))

def diffusion (β : ℝ) (V : Lift) (t : ℝ) : ℝ :=
  (β / Real.Gamma (1-β)) * ∫ z in Ioi (0:ℝ), jump β V z t

def residual (β ν : ℝ) (V : Lift) (g : RFun) (t : ℝ) : ℝ :=
  law β⁻¹ (V 0) g t + ν * diffusion β V t

def left (f : RFun) (t : ℝ) : ℝ := Real.exp (t/2) * deriv f t
def right (g : RFun) (t : ℝ) : ℝ := Real.exp (-t/2) * deriv (deriv g) t
def center (f : RFun) (t : ℝ) : ℝ := Real.exp (t/2) * f t

def ft (u : RFun) (ξ : ℝ) : ℂ := 𝓕 (fun t => (u t : ℂ)) ξ

def shift (x : ℝ) : ℂ := 1 / 2 + x * Complex.I

/-- Stream multiplier after removing the constant part of the lift. -/
def factor (x : ℝ) : ℂ :=
  Complex.tan (((shift x + 1) * Real.pi) / 2) / (shift x + 1)

def signSymbol (x : ℝ) : ℝ := (-(shift x)^3 * factor x).re

/-- Fourier convention in logarithmic radius with physical wavenumber 2πξ. -/
def StreamLaw (f g : RFun) : Prop :=
  ∀ ξ : ℝ, ft (right g) ξ =
    (shift (2*Real.pi*ξ))^2 * factor (2*Real.pi*ξ) * ft (center f) ξ

end DSQG.Fisher

