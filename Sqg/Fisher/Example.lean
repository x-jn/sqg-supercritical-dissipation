/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Exclusion

/-! # A nonzero pair of harmonic lifts from a pole below the boundary -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

def D (z t : ℝ) := (1+z)^2 + Real.exp t ^ 2
def V (z t : ℝ) := 2 * (1+z) / D z t ^ 2
def g (t : ℝ) := 1 / D 0 t
def P (φ t : ℝ) := 1 + 2 * Real.exp t * Real.sin φ + Real.exp t ^ 2
def W (φ t : ℝ) := Real.exp (-t/2) * Real.cos φ * (1 / P φ t - 1)
def U (φ t : ℝ) := deriv (fun θ => W θ t) φ
def Q (φ t : ℝ) := deriv (fun θ => U θ t) φ

theorem D_pos (z t : ℝ) : 0 < D z t := by unfold D; positivity

theorem P_pos {φ : ℝ} (hφ : φ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (t : ℝ) : 0 < P φ t := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1
    (hφ.2.trans (half_le_self Real.pi_pos.le))
  unfold P
  positivity

end DSQG.Fisher.Pole

