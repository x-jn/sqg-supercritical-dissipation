/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis
public import Sqg.Transport.Convolution

/-!
# Classical transport equation for the periodic SQG scalar

The velocity is the rotated gradient of the inverse Fourier radius potential.
It is divergence free. The time derivative equation is pointwise, including
the one-sided derivatives at the endpoints of each closed interval.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a : Field} {β ν S t : ℝ} {f : History}

theorem Solves.transport (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun s => scalar (f s) x)
      (-(fderiv ℝ (scalar (f t)) x (flow (f t) x)) - ν * scalar (diss β (f t)) x)
      (Icc 0 S) t := by
  have ha : Datum (f t) := ⟨hf.reality t ht, hf.rapid.atTime ht⟩
  have hd := hf.scalar_deriv hb hu ht x
  rw [scalar_rhs ha hb.le, mul_comm (scalar (velX (f t)) x),
    mul_comm (scalar (velY (f t)) x)] at hd
  rw [ha.2.fderiv_scalar]
  exact hd

end DSQG
