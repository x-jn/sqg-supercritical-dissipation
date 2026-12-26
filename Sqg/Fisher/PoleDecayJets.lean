/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example

/-! # Derivatives of the two Fisher densities for the pole below the boundary -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole.DecayCalc

open Real

def H (z t : ℝ) : ℝ := 32 * (1+z) * exp t^4 / D z t^4
def R (z t : ℝ) : ℝ := 32 * (1+z) * exp t^2 / D z t^4
def K (z t : ℝ) : ℝ := exp t^2 / D z t
def L (z t : ℝ) : ℝ := (1+z)^2 / D z t

def H₁ (z t : ℝ) : ℝ := (1 - 8 * L z t) * (32 * exp t^4 / D z t^4)
def H₂ (z t : ℝ) : ℝ := (80 * L z t - 24) * (1 / D z t) * H z t

def R₁ (z t : ℝ) : ℝ := (2 - 8 * K z t) * R z t
def R₂ (z t : ℝ) : ℝ := (4 - 48 * K z t + 80 * K z t ^ 2) * R z t

private theorem dzD (z t : ℝ) :
    HasDerivAt (fun u => D u t) (2 * (1+z)) z := by
  simpa only [D, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    ((((hasDerivAt_id' z).const_add 1).pow 2).add_const (exp t ^ 2))

private theorem dtD (z t : ℝ) : HasDerivAt (D z) (2 * exp t ^ 2) t := by
  convert! (((Real.hasDerivAt_exp t).pow 2).const_add ((1+z)^2)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem dtV (z t : ℝ) :
    HasDerivAt (V z) (-8 * (1+z) * exp t ^ 2 / D z t^3) t := by
  have h := (D_pos z t).ne'
  convert! (hasDerivAt_const t (2 * (1+z))).div
    ((dtD z t).pow 2) (pow_ne_zero 2 h) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem heat_eq : heatDen V = H := by
  funext z t
  rw [heatDen, den, (dtV z t).deriv, V, H]
  by_cases ha : 1 + z = 0
  · simp [ha]
  have h := (D_pos z t).ne'
  field_simp
  ring

theorem radial_eq : radDen V = R := by
  funext z t
  rw [radDen, heat_eq, H, R, show -2 * t = -(t+t) by ring, exp_neg, exp_add]
  have he := (exp_pos t).ne'
  have hd := (D_pos z t).ne'
  field_simp

theorem dzH (z t : ℝ) : HasDerivAt (fun u => H u t) (H₁ z t) z := by
  have h := (D_pos z t).ne'
  convert! ((((hasDerivAt_id' z).const_add 1).const_mul 32).mul_const (exp t^4)).div
    ((dzD z t).pow 4) (pow_ne_zero 4 h) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  unfold H₁ L
  field_simp
  ring

theorem dzH₁ (z t : ℝ) : HasDerivAt (fun u => H₁ u t) (H₂ z t) z := by
  have h := (D_pos z t).ne'
  have dl := (((hasDerivAt_id' z).const_add 1).pow 2).div (dzD z t) h
  convert! ((dl.const_mul 8).const_sub 1).mul
    ((hasDerivAt_const z (32 * exp t^4)).div ((dzD z t).pow 4) (pow_ne_zero 4 h))
    using 1
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold H₂ L H
  field_simp
  ring

theorem dtR (z t : ℝ) : HasDerivAt (R z) (R₁ z t) t := by
  have h := (D_pos z t).ne'
  convert! (((hasDerivAt_exp t).pow 2).const_mul (32 * (1+z))).div
    ((dtD z t).pow 4) (pow_ne_zero 4 h) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold R₁ K R
  field_simp
  ring

theorem dtR₁ (z t : ℝ) : HasDerivAt (R₁ z) (R₂ z t) t := by
  have h := (D_pos z t).ne'
  have dk := ((hasDerivAt_exp t).pow 2).div (dtD z t) h
  convert! ((dk.const_mul 8).const_sub 2).mul (dtR z t) using 1
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold R₂ R₁ K
  field_simp
  ring

theorem azH : az H = H₁ := funext fun z => funext fun t => (dzH z t).deriv
theorem azH₁ : az H₁ = H₂ := funext fun z => funext fun t => (dzH₁ z t).deriv
theorem logR : atLog R = R₁ := funext fun z => funext fun t => (dtR z t).deriv
theorem logR₁ : atLog R₁ = R₂ := funext fun z => funext fun t => (dtR₁ z t).deriv

theorem continuous_H (z : ℝ) : Continuous (H z) := by
  unfold H D
  fun_prop (disch := intro t; positivity)

theorem continuous_H₁ (z : ℝ) : Continuous (H₁ z) := by
  unfold H₁ L D
  fun_prop (disch := intro t; positivity)

theorem continuous_H₂ (z : ℝ) : Continuous (H₂ z) := by
  unfold H₂ L H D
  fun_prop (disch := intro t; positivity)

theorem continuous_R₂ (z : ℝ) : Continuous (R₂ z) := by
  unfold R₂ K R D
  fun_prop (disch := intro t; positivity)

end DSQG.Fisher.Pole.DecayCalc
