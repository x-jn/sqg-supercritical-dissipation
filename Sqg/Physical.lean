/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
namespace DSQG

abbrev Point := ℝ × ℝ

def phase (k : Mode) (x : Point) : ℂ :=
  Complex.exp (Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

def synth (a : Field) (x : Point) : ℂ := ∑' k, a k * phase k x

def potential (a : Field) : Field := fun k => a k / (radius k : ℂ)

def dx (a : Field) : Field := fun k => Complex.I * (k.1 : ℂ) * a k

def dy (a : Field) : Field := fun k => Complex.I * (k.2 : ℂ) * a k

def diss (β : ℝ) (a : Field) : Field := fun k => ((radius k ^ β : ℝ) : ℂ) * a k

def velX (a : Field) : Field := -dy (potential a)
def velY (a : Field) : Field := dx (potential a)

def scalar (a : Field) (x : Point) : ℝ := (synth a x).re
def flow (a : Field) (x : Point) : Point := (scalar (velX a) x, scalar (velY a) x)

end DSQG
