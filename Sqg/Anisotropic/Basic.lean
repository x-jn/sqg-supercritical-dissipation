/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds
public import Sqg.GalerkinODE.Box
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Wavenumbers for physical fields periodic in the second coordinate at a short period -/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic

def grid (L : ℕ) (k : Mode) : Prop := (L : ℤ) ∣ k.2

def width (L : ℕ) (k : Mode) : ℝ :=
  1 + |(k.1 : ℝ)| + |(k.2 : ℝ)| / (L : ℝ)

def factor (L : ℕ) (u : ℝ) (k : Mode) : ℝ :=
  if k.2 = 0 then ((L : ℝ) + width L k)^2 * width L k^4
  else (width L k + u) * width L k^5

def speed (β ν : ℝ) (L : ℕ) : ℝ := ν * (L : ℝ) ^ β

def finish (L : ℕ) (P : ℝ) : ℝ := 24 * Real.log (L : ℝ) / P

def boost (P t : ℝ) : ℝ := Real.exp (P * t / 4)

def strip (L : ℕ) (P t : ℝ) : ℝ :=
  1 + (Real.exp (-(P*t/4)) - 1) / 16 - P * t / (64 * (L : ℝ))

def cost (L : ℕ) (P t : ℝ) (k : Mode) : ℝ :=
  factor L (boost P t) k * Real.exp (strip L P t * width L k)

def loss (L : ℕ) (P t : ℝ) (k : Mode) : ℝ :=
  P / 256 * ((boost P t)⁻¹ + (L : ℝ)⁻¹) * width L k

def seed (L : ℕ) (k : Mode) : ℝ := factor L 1 k * Real.exp (width L k)

def Prepared (β ν : ℝ) (L : ℕ) (a : Field) : Prop :=
  (∀ k, a k ≠ 0 → grid L k) ∧
  ∀ s : Finset Mode, (∑ k ∈ s, seed L k * ‖a k‖) < speed β ν L / 2^48

end DSQG.Anisotropic

