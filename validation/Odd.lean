/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg
import Solution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open PeriodicSQG Set

variable {φ : X → ℝ} {θ : Path} {ν S : ℝ}

/-- Positivity in one half-period requires no drift bound. -/
example (hn : 0 < ν) (h : solves (3/4) ν φ θ S)
    (ho : ∀ x : X, φ (x.1,-x.2) = -φ x)
    (hi : ∀ x : X, x.2 ∈ Icc (0 : ℝ) Real.pi → 0 ≤ φ x)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x : X) (hx : x.2 ∈ Icc (0 : ℝ) Real.pi) :
    0 ≤ θ t x := by
  have hp := (oddComparison _ ν S (by norm_num) (by norm_num) hn φ θ h ho).2
  have he := hp (-1) (fun _ => 0) (fun _ => 0)
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun y hy => by simpa only [neg_one_mul, zero_mul, neg_nonpos] using hi y hy)
    (fun _ _ _ _ => by simp) t ht x hx
  simpa using he

/-- For arbitrary input size, the normal velocity alone determines a
comparison rate on the half square. -/
example {β A : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ha : 0 ≤ A)
    (h : solves β ν φ θ S) (ho : ∀ x : X, φ (x.1,-x.2) = -φ x)
    (hi : ∀ x : X, x.2 ∈ Icc (0 : ℝ) Real.pi → |φ x| ≤ A * Real.sin x.2)
    (K k : ℝ → ℝ) (hz : K 0 = 0)
    (hd : ∀ t ∈ Icc 0 S, HasDerivWithinAt K (k t) (Icc 0 S) t)
    (hv : ∀ t ∈ Icc 0 S, ∀ x : X, x.2 ∈ Ioo (0 : ℝ) Real.pi →
      -(velocity (fourier (θ t)) x).2 * Real.cos x.2 ≤ k t * Real.sin x.2)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x : X) (hx : x.2 ∈ Icc (0 : ℝ) Real.pi) :
    |θ t x| ≤ A * Real.exp (K t - ν * t) * Real.sin x.2 := by
  let B := fun t => A * Real.exp (K t - ν * t)
  have hB (r : ℝ) (hr : r ∈ Icc 0 S) :
      HasDerivWithinAt B (B r * (k r - ν)) (Icc 0 S) r := by
    have he := ((hd r hr).sub ((hasDerivWithinAt_id r (Icc 0 S)).const_mul ν)).exp.const_mul A
    simp only [mul_one] at he
    rw [show B r * (k r - ν) = A * (Real.exp (K r - ν*r) * (k r - ν)) by unfold B; ring]
    exact he
  have claim (σ : ℝ) (hs : ∀ v : ℝ, σ * v ≤ |v|) :
      σ * θ t x ≤ B t * Real.sin x.2 := by
    apply (oddComparison _ ν S hb hu hn φ θ h ho).2 σ B _ hB _ _ t ht x hx
    · intro y hy
      simpa [B,hz] using (hs (φ y)).trans (hi y hy)
    · intro r hr y hy
      have hbr : 0 ≤ B r := mul_nonneg ha (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_right (hv r hr y hy) hbr]
  apply abs_le.mpr
  exact ⟨neg_le.mp (by simpa using claim (-1) (fun v => by simpa using neg_le_abs v)),
    by simpa using claim 1 (fun v => by simpa using le_abs_self v)⟩

#print axioms PeriodicSQG.oddComparison
#print axioms DSQG.North.scalar_anti
#print axioms DSQG.North.anti_solves
#print axioms DSQG.North.anti_zero
#print axioms DSQG.North.laplacian_local
#print axioms DSQG.North.sine_difference
#print axioms DSQG.North.comparison
#print axioms DSQG.North.resolvent_bound
#print axioms DSQG.North.diss_bound
#print axioms DSQG.North.barrier
