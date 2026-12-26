/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg
import Solution

open PeriodicSQG Set Filter Topology

/-- At a single fixed exponent, choose both the physical size of the two
coefficients and the minimum vertical wavenumber before selecting the datum. -/
example {ν : ℝ} (hn : 0 < ν) (M : ℝ) (hM : 0 < M) (N : ℕ) :
    ∃ L : ℕ, N < L ∧ admissible (twoFast M L) ∧
      fourier (twoFast M L) (0,(L : ℤ)) = (M : ℂ) ∧
      fourier (twoFast M L) (1,(L : ℤ)*2) = (M : ℂ) ∧
      fourier (twoFast M L) (1,(L : ℤ)*3) = 0 ∧
      ∃ θ, globalSolution (3/4) ν (twoFast M L) θ ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), M^2/2 * t < ‖fourier (θ t) (1,(L : ℤ)*3)‖ := by
  obtain ⟨c,hc,h⟩ := fastTransfer
  let b : ℝ := 3/4
  have hb : 0 < b := by norm_num [b]
  let R := M / (c * ν)
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (max ((N : ℝ) + 2) (R^b⁻¹))
  have hL₀ : N + 2 < L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hL)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr.le b⁻¹)
    (le_trans (le_max_right _ _) hL.le) hb.le
  rw [← Real.rpow_mul hr.le,inv_mul_cancel₀ hb.ne',Real.rpow_one] at hpow
  have hbd : |M| ≤ c * (ν * (L : ℝ)^b) := by
    rw [abs_of_pos hM,← mul_assoc]
    exact (div_le_iff₀' (mul_pos hc hn)).mp hpow
  exact ⟨L,by omega,h b ν hb (by norm_num [b]) hn L (by omega) M (abs_pos.mpr hM.ne') hbd⟩

/-- The profile theorem is a statement on the original velocity and dissipation. -/
example (F : X → ℝ) (hF : admissible F) {M : ℝ} (hm : shapeBudget F M)
    {ν : ℝ} (hn : 0 < ν) (L : ℕ) (hl : 2 ≤ L) :
    ∃ θ, globalSolution (3/4) ν
      (fun x => (ν * (L : ℝ)^((3:ℝ)/4) / (2^50*M)) * F (x.1,(L : ℝ)*x.2)) θ := by
  have hp : 0 < M := zero_lt_one.trans_le hm.1
  exact (oscillatory (3/4) ν (by norm_num) (by norm_num) hn F M hF hm L hl _
    (le_of_eq (abs_of_nonneg (by positivity)))).2

#print axioms PeriodicSQG.oscillatory
#print axioms PeriodicSQG.fastTransfer
#print axioms DSQG.Anisotropic.wiener
#print axioms DSQG.Anisotropic.lattice
#print axioms DSQG.Anisotropic.vert_min
#print axioms DSQG.Anisotropic.symbol_bound
#print axioms DSQG.Anisotropic.Weights.boost_finish
#print axioms DSQG.Anisotropic.Weights.strip_lower
#print axioms DSQG.Anisotropic.Weights.low
#print axioms DSQG.Anisotropic.Weights.last
#print axioms DSQG.Anisotropic.Weights.cost_deriv
#print axioms DSQG.Anisotropic.control_pair
#print axioms DSQG.Anisotropic.control_low
#print axioms DSQG.Anisotropic.control_last
#print axioms DSQG.Anisotropic.galerkin_estimate
#print axioms DSQG.Anisotropic.bridge
#print axioms DSQG.Anisotropic.bridge_cofinal
#print axioms DSQG.Anisotropic.global_of_prepared
#print axioms DSQG.Anisotropic.stretch_coeff
#print axioms DSQG.Anisotropic.stretch_prepared
#print axioms DSQG.Anisotropic.StretchExample.smooth
#print axioms DSQG.Anisotropic.StretchExample.prepared
#print axioms DSQG.Anisotropic.StretchExample.absent
#print axioms DSQG.Anisotropic.StretchExample.waves
#print axioms DSQG.Anisotropic.StretchExample.magnitude_gt
#print axioms DSQG.Anisotropic.StretchExample.transfer
#print axioms DSQG.Anisotropic.StretchExample.growth


/- A single ordered interaction violates the symmetrized estimate. -/

namespace DSQG.Anisotropic

local notation "N" => (16777216 : ℕ)
private def a : Mode := (0,16777216)
private def b : Mode := (1,-16777216)

private theorem ga : grid N a := by simp [grid,a]
private theorem gb : grid N b := by simp [grid,b]

theorem joint_at_pair :
    factor N 1 (a+b) * |coupling a b + coupling b a| ≤
      2^20 * ((1:ℝ)⁻¹ + (N:ℝ)⁻¹) * (width N a + width N b) * factor N 1 a * factor N 1 b :=
  symbol_bound (by norm_num) (by norm_num) a b ga gb

theorem unsigned_at_pair :
    2^20 * ((1:ℝ)⁻¹ + (N:ℝ)⁻¹) * (width N a + width N b) * factor N 1 a * factor N 1 b <
      factor N 1 (a+b) * |coupling a b| := by
  have hr : radius a = 16777216 := by
    have h : radius a ^ 2 = (16777216:ℝ)^2 := by rw [radius_sq]; norm_num [a]
    exact (sq_eq_sq₀ (radius_nonneg _) (by positivity)).mp h
  rw [coupling,hr]
  norm_num [factor,width,wedge,a,b]

#print axioms DSQG.Anisotropic.joint_at_pair
#print axioms DSQG.Anisotropic.unsigned_at_pair

end DSQG.Anisotropic
