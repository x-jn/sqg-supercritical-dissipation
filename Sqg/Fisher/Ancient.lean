/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Evolution

/-! # An exponential obstruction for time-dependent affine profiles -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set Filter Topology

def traceAt (V : ℝ → Lift) (s : ℝ) := V s 0

/-- Time-dependent full planar similarity residual. -/
def evolving (β ν : ℝ) (V : ℝ → Lift) (g h k d : Lift) (s x y : ℝ) : ℝ :=
  deriv (fun σ => plane (traceAt V σ) (h σ) x y) s +
    planarResidual β ν (V s) (g s) (h s) (k s) (d s) x y

variable {V : ℝ → Lift} {g h k d : Lift} {s β ν : ℝ}

theorem time_plane (ht : Temporal (traceAt V) s) (x y : ℝ)
    (hh : DifferentiableAt ℝ (fun σ => h σ y) s) :
    deriv (fun σ => plane (traceAt V σ) (h σ) x y) s =
      -x*y*az (traceAt V) s (Real.log y) + az h s y :=
  (((ht.smooth.self_of_nhds (Real.log y)).2.1.hasDerivAt.const_mul
    (-x*y)).add hh.hasDerivAt).deriv

/-- The offset disappears when testing at two points of a horizontal line. -/
theorem evolution_reduction (ht : Temporal (traceAt V) s)
    (hc : Classical β (V s) (g s))
    (hh : DifferentiableOn ℝ (h s) (Ioi 0)) (hk : DifferentiableOn ℝ (k s) (Ioi 0))
    (htime : ∀ y > 0, DifferentiableAt ℝ (fun σ => h σ y) s)
    (he : ∀ x y : ℝ, 0 < y → evolving β ν V g h k d s x y = 0) :
    ∀ t, az (traceAt V) s t + residual β ν (V s) (g s) t = 0 := by
  intro t
  have hy := Real.exp_pos t
  have hx := difference β ν (d s) hc.endpoints hy
    (hh.differentiableAt (Ioi_mem_nhds hy)) (hk.differentiableAt (Ioi_mem_nhds hy)) 1
  have he' (x : ℝ) := he x _ hy
  simp only [evolving, time_plane ht _ _ (htime _ hy), Real.log_exp] at he'
  rw [Real.log_exp] at hx
  apply (mul_eq_zero.mp (show Real.exp t *
      (az (traceAt V) s t + residual β ν (V s) (g s) t) = 0 from ?_)).resolve_left hy.ne'
  linear_combination hx - he' 1 + he' 0

end DSQG.Fisher
