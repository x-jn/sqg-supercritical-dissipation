/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cancellation

/-! # Weighted moments for the two dissipative balances -/
@[expose] public section
noncomputable section
namespace DSQG

def massLoss (β : ℝ) (a : Field) : ℝ := energy (fun k => radius k ^ β) a

def hamLoss (β : ℝ) (a : Field) : ℝ :=
  energy (fun k => (radius k)⁻¹ * radius k ^ β) a

def excess (a : Field) : ℝ := mass a - ham a

def excessLoss (β : ℝ) (a : Field) : ℝ := massLoss β a - hamLoss β a

def shell (a : Field) : Field := fun k => if radius k = 1 then a k else 0

def tailField (a : Field) : Field := fun k => if radius k = 1 then 0 else a k

def sobLoss (β : ℝ) (m : ℕ) (a : Field) : ℝ :=
  energy (fun k => weight m k ^ 2 * radius k ^ β) a

end DSQG
