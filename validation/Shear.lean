/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg
import Solution

open PeriodicSQG Set Filter Topology

/-- Explicit application with unrestricted support at dissipation order three quarters. -/
example {φ : X → ℝ} {ν h A Y : ℝ} (ha : admissible φ) (hn : 0 < ν)
    (hh : 0 < h) (ht : h ≤ 1/4)
    (hy : ∀ k : K, r k = 1 → k.2 ≠ 0 → ‖fourier φ k‖ ≤ Y)
    (hc : shearBudget (3/4) ν h A
      (Y + Real.sqrt (mass (fourier φ)) * Real.sqrt (excess (fourier φ))/ν) (fourier φ)) :
    ∃ θ, globalSolution (3/4) ν φ θ ∧
      ∀ t, 0 ≤ t → Summable (fun k => shearWeight h k * ‖fourier (θ t) k‖^2) ∧
        Real.exp (ν*t) * shearEnergy h (fourier (θ t)) ≤ shearEnergy h (fourier φ) :=
  (shearStability (3/4) ν h A (by norm_num) (by norm_num) hn hh ht φ ha).2.2
    (Or.inr ⟨Y,hy,hc⟩)

/-- A fixed support with a variable aspect parameter and a strictly positive output slope. -/
example {h : ℝ} (hh : 0 < h) (ht : h ≤ 1/4) :
    let m := (1:ℝ) / (2^30 * h * h^((3:ℝ)/4))
    let d := m * h^2 * Real.sqrt h
    let φ := fun x : X => 2*m*Real.cos x.1 + 2*d*Real.cos (2*x.2)
    fourier φ (1,2) = 0 ∧ ∃ θ, globalSolution (3/4) 1 φ θ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (m*d/2) * t < ‖fourier (θ t) (1,2)‖ :=
  (shearWaves (3/4) 1 h (by norm_num) (by norm_num) one_pos hh ht).2.2.2.2

#print axioms PeriodicSQG.shearStability
#print axioms PeriodicSQG.shearWaves
#print axioms DSQG.Shear.lattice
#print axioms DSQG.Shear.schur
#print axioms DSQG.Shear.sob_control
#print axioms DSQG.Shear.triad_sum
#print axioms DSQG.Shear.tail_kernel
#print axioms DSQG.Shear.unit_kernel
#print axioms DSQG.Shear.major_sum
#print axioms DSQG.Shear.major_bound
#print axioms DSQG.Shear.transfer_bound
#print axioms DSQG.Shear.parity
#print axioms DSQG.Shear.transverse_bound
#print axioms DSQG.Shear.decay
#print axioms DSQG.Shear.continuation
#print axioms DSQG.Shear.parity_stability
#print axioms DSQG.Shear.full_stability
#print axioms DSQG.Shear.waves_allowed
#print axioms DSQG.Shear.waves_ray
#print axioms DSQG.Shear.physical
#print axioms DSQG.Shear.waves_physical

/-- The horizontal branch has genuine examples at viscosity one. -/
example (ε : ℝ) (he : 0 < ε) :
    ∃ φ θ, admissible φ ∧ globalSolution (3/4) 1 φ θ ∧
      ‖fourier φ (1,0)‖ = 2^24 ∧ (∀ᶠ t in 𝓝[>] (0:ℝ),
        shearEnergy (1/4) (fourier φ) < shearEnergy (1/4) (fourier (θ t))) := by
  have hp : (1:ℝ)/4 ≤ ((1:ℝ)/4)^((3:ℝ)/4) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by norm_num : (3:ℝ)/4 ≤ 1)
  obtain ⟨φ,θ,ha,hg,hm,_,_,_,ht⟩ :=
    shearRise (3/4) 1 (1/4) (2^24) ε (by norm_num) (by norm_num)
      one_pos (by norm_num) le_rfl (by norm_num) he 4 (by norm_num)
      (1,0) (Or.inl rfl) (by norm_num; linarith only [hp])
  exact ⟨φ,θ,ha,hg,hm,ht⟩

#print axioms PeriodicSQG.shearRise
#print axioms DSQG.Shear.unit_kernel_lower
#print axioms DSQG.Shear.Lattice.bounds
#print axioms DSQG.Shear.evenLines_solves
#print axioms DSQG.Shear.waves_separation
#print axioms DSQG.Shear.transverse_drift
#print axioms DSQG.Shear.unit_mode_bound
#print axioms DSQG.Shear.unit_mode_drift
#print axioms DSQG.Shear.Sharpness.sharp_total
#print axioms DSQG.Shear.Sharpness.global_rise
#print axioms DSQG.Shear.Sharpness.growing_tail
