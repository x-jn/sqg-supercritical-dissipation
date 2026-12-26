/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Balances

/-! # A pair of truncated moments on the entire Fourier lattice -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade

def w (N : ℝ) (k : Mode) : ℝ := min (radius k) N ^ 3

def v (N : ℝ) (k : Mode) : ℝ := w N k / max (radius k) N

def Y (N : ℝ) (a : Field) : ℝ := energy (w N) a

def Z (N : ℝ) (a : Field) : ℝ := energy (v N) a

def D (β N : ℝ) (a : Field) : ℝ :=
  energy (fun k => w N k * radius k ^ β) a

def G (β N : ℝ) (a : Field) : ℝ :=
  energy (fun k => v N k * radius k ^ β) a

def F (W : Mode → ℝ) (a : Field) : ℝ :=
  ∑' k, W k * pair (a k) (adv a a k)

def low (N : ℝ) (k : Mode) : ℝ := if radius k ≤ N then radius k else 0

def grad (N : ℝ) (a : Field) : ℝ := ∑' k, low N k * ‖a k‖

def critical (β : ℝ) (a : Field) : ℝ :=
  energy (fun k => radius k ^ (4 - 2 * β)) a

def normScale (β N : ℝ) : ℝ := N ^ (2 * β - 1)

def small (ν : ℝ) : ℝ := (ν / 2^32)^2

end DSQG.Cascade
