/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg
import Solution

open PeriodicSQG Set Filter Topology

/-- Apply the necessary condition to the fixed strictly supercritical exponent. -/
example {φ : X → ℝ} {θ : Path} {ν T : ℝ}
    (hm : firstFailure (3/4) ν φ θ T) (hd : admissible φ) (hn : 0 < ν)
    (s : ℝ) (hs : s < T) :
    ∃ t ∈ Ioo (max 0 s) T, ∀ N L : ℝ, 0 ≤ L →
      24 * max N 0 * ((2 * max N 0 + 1) * Real.sqrt (mass (fourier φ))) + L ≤
          0 + (1/2) / (T-t) →
        ∃ q : K, N < r q ∧
          Summable (fun p => if N < r p then netRate (fourier (θ t)) p q else 0) ∧
          ν * r q ^ ((3:ℝ)/4) + L <
            ∑' p, if N < r p then netRate (fourier (θ t)) p q else 0 :=
  ((directedTransfer _ ν T (by norm_num : (0:ℝ) < 3/4) (by norm_num) hn φ θ hd).2.mp
    hm).2.2 s (1/2) 0 hs (by norm_num)

/-- The same test actually excludes a competitor through the endpoint. -/
example {φ : X → ℝ} {θ : Path} {ν T : ℝ} (hd : admissible φ) (hn : 0 < ν) (ht : 0 < T)
    (h : ∀ S, 0 < S → S < T → solves (3/4) ν φ θ S)
    (hh : netBursts (3/4) ν T (mass (fourier φ)) θ) :
    ¬ ∃ ψ, solves (3/4) ν φ ψ T := by
  have hm := (directedTransfer (3/4) ν T (by norm_num) (by norm_num) hn φ θ hd).2.mpr
    ⟨ht,h,hh⟩
  rintro ⟨ψ,hψ⟩
  exact (lt_irrefl T) (hm.2.2 T ψ hψ).1

#print axioms PeriodicSQG.directedTransfer
#print axioms DSQG.Directed.work_split
#print axioms DSQG.Directed.kernel_dominates
#print axioms DSQG.Directed.charge_support
#print axioms DSQG.Directed.charge_swap
#print axioms DSQG.Directed.charge_le
#print axioms DSQG.Directed.signed_identity
#print axioms DSQG.Directed.signed_abs
#print axioms DSQG.Directed.signedHigh_summable
#print axioms DSQG.Directed.work_signed
#print axioms DSQG.Directed.low_budget
#print axioms DSQG.Directed.net_bound
#print axioms DSQG.Directed.clock_pulse
#print axioms DSQG.Directed.primitive_lower
#print axioms DSQG.Directed.accumulated
#print axioms DSQG.Directed.physical_directional
#print axioms DSQG.Directed.physical_simultaneous
#print axioms DSQG.Directed.extension_bound
#print axioms DSQG.Directed.physical_iff
#print axioms DSQG.Directed.moving_budget
#print axioms DSQG.Directed.moving_pulse
#print axioms DSQG.Directed.forward_witness

example (L : ℝ) : ∃ φ θ, admissible φ ∧ globalSolution (3/4) 1 φ θ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), r (0,2) ^ ((3:ℝ)/4) + L <
      ∑' p, if 0 < r p then netRate (fourier (θ t)) p (0,2) else 0 := by
  obtain ⟨φ,θ,hd,hg,h⟩ := transientTransfer (3/4) 1 (by norm_num) (by norm_num) one_pos L
  refine ⟨φ,θ,hd,hg,?_⟩
  filter_upwards [h] with t ht
  simpa only [one_mul] using ht.2

#print axioms PeriodicSQG.transientTransfer
#print axioms DSQG.Directed.row_finite
#print axioms DSQG.Directed.high_tendsto
#print axioms DSQG.Directed.row_initial
#print axioms DSQG.DirectedExample.datum
#print axioms DSQG.DirectedExample.small_global
#print axioms DSQG.DirectedExample.row_radical
#print axioms DSQG.DirectedExample.row_at_zero
#print axioms DSQG.DirectedExample.row_discontinuous
#print axioms DSQG.DirectedExample.large_global
