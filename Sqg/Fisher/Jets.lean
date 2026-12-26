/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Base

/-! # Classical radial derivatives of the Poisson extension -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

def az (V : Lift) (z t : ℝ) := deriv (fun u => V u t) z
def atLog (V : Lift) (z t : ℝ) := deriv (V z) t

/-- The harmonic equation in logarithmic radius. -/
def Laplace (V : Lift) (z t : ℝ) :=
  az (az V) z t + Real.exp (-2*t) * (atLog (atLog V) z t + atLog V z t)

/-- A pointwise classical harmonic jet, with the differentiated equation. -/
structure Jet (V : Lift) (z t : ℝ) : Prop where
  pos : 0 < V z t
  dr : DifferentiableAt ℝ (V z) t
  drr : DifferentiableAt ℝ (atLog V z) t
  drrr : DifferentiableAt ℝ (atLog (atLog V) z) t
  dz : DifferentiableAt ℝ (fun u => V u t) z
  dzz : DifferentiableAt ℝ (fun u => az V u t) z
  dzr : DifferentiableAt ℝ (fun u => atLog V u t) z
  dzzr : DifferentiableAt ℝ (fun u => az (atLog V) u t) z
  harmonic : Laplace V z t = 0
  differentiated : Laplace (atLog V) z t =
    2 * Real.exp (-2*t) * (atLog (atLog V) z t + atLog V z t)

end DSQG.Fisher

