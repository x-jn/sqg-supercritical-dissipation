/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Net
public import Sqg.Basin
public import Sqg.Fourier.Lifespan

/-! # A flat Fourier weight for a decaying unit shear -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

def rho (h : ℝ) (k : Mode) : ℝ :=
  max 1 (max (h * |(k.1 : ℝ)|) |(k.2 : ℝ)|)

def gap (k : Mode) : ℝ := if 1 < radius k then 1 - (radius k)⁻¹ else 0

def w (h : ℝ) (k : Mode) : ℝ := gap k * rho h k ^ 6

def H (h : ℝ) (a : Field) : ℝ := energy (w h) a

def Z (β h : ℝ) (a : Field) : ℝ := energy (fun k => w h k * radius k ^ β) a

def amp (h : ℝ) (a : Field) (k : Mode) : ℝ :=
  if 1 < radius k then rho h k ^ 3 * ‖a k‖ else 0

def loss (β h : ℝ) (a : Field) (k : Mode) : ℝ := amp h a k ^ 2 * radius k ^ β

def alpha (β h : ℝ) := h ^ β / h

def lin (β h A Y : ℝ) := A * h * h ^ β + Y * alpha β h

def cost (β h A Y : ℝ) (a : Field) :=
  lin β h A Y + alpha β h * Real.sqrt (H h a) / Real.sqrt h

def transfer (h : ℝ) (a : Field) : ℝ :=
  ∑' k, w h k * pair (a k) (adv a a k)

def coeff (h : ℝ) (p q r : Mode) : ℝ :=
  w h r * ((radius p)⁻¹ - (radius q)⁻¹) +
  w h p * ((radius q)⁻¹ - (radius r)⁻¹) +
  w h q * ((radius r)⁻¹ - (radius p)⁻¹)

def triad (h : ℝ) (a : Field) (p q : Mode) : ℝ :=
  coeff h p q (third p q) * (wedge p q * Directed.phase a p q)

def trilinear (β h : ℝ) (a : Field) (p q : Mode) : ℝ :=
  (rho h p ^ 2)⁻¹ * (amp h a p * amp h a q * amp h a (third p q)) * radius q ^ β

def linear (β h : ℝ) (a : Field) (p q : Mode) : ℝ :=
  if radius p = 1 then loss β h a q + loss β h a (third p q) else 0

def major (β h A Y : ℝ) (a : Field) (p q : Mode) : ℝ :=
  lin β h A Y * linear β h a p q +
  alpha β h * (trilinear β h a p q + trilinear β h a p (third p q))

def transverse (a : Field) (Y : ℝ) : Prop :=
  ∀ k : Mode, radius k = 1 → k.2 ≠ 0 → ‖a k‖ ≤ Y

def evenLines (a : Field) : Prop := ∀ k, ¬ (2:ℤ) ∣ k.2 → a k = 0

def allowed (β ν h A Y : ℝ) (a : Field) : Prop :=
  0 < h ∧ h ≤ 1/4 ∧ 0 ≤ A ∧ 0 ≤ Y ∧ mass a ≤ A^2 ∧
    (2:ℝ)^24 * cost β h A Y a ≤ ν

def ParityStability : Prop :=
  ∀ β ν h A : ℝ, 0 < β → β ≤ 1 → 0 < ν → ∀ a,
    Datum a → evenLines a → allowed β ν h A 0 a → ∃ f, Global β ν a f

def FullStability : Prop :=
  ∀ β ν h A Y : ℝ, 0 < β → β ≤ 1 → 0 < ν → ∀ a,
    Datum a → transverse a Y →
    allowed β ν h A (Y + Real.sqrt (mass a) * Real.sqrt (excess a) / ν) a → ∃ f, Global β ν a f

end DSQG.Shear
