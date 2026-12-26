/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Planar
public import Sqg.Fisher.Bochner
public import Sqg.Fisher.Convex
public import Sqg.Fisher.Heat
public import Sqg.Fisher.Pair
public import Sqg.Fisher.Polar

/-!
# The compressive orientation cannot give a stationary affine profile

The only extension assumptions are equations, boundary conditions, smoothness
and decay. The Mellin multiplier, both sign inequalities and the integrated
identity are conclusions of the preceding modules.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set

/-- Regularity and harmonic extension data for a positive amplitude in the
compressive orientation. The stream potential is specified up to a constant
of the radial lift, which disappears from the transport pairing. -/
structure Classical (β : ℝ) (V : Lift) (g : RFun) : Prop where
  endpoints : Endpoints (V 0) g
  rapid : Rapid (center (V 0))
  stream : ∃ (a : ℝ) (W U P : Lift), Polar (V 0) g a W U P
  heat : HeatRegular β V
  harmonic : ∀ z t, 0 < z → Jet V z t
  estimates : Decay (heatDen V) (radDen V)

variable {β ν : ℝ} {V : Lift} {g h k d : RFun}

theorem Classical.pairing (h : Classical β V g) :
    Integrable (fun t => deriv (V 0) t * deriv (deriv g) t) ∧
      0 ≤ ∫ t, deriv (V 0) t * deriv (deriv g) t := by
  obtain ⟨_, _, _, _, hp⟩ := h.stream
  obtain ⟨hr, hl⟩ := hp.stream h.endpoints.dg h.endpoints.ddg
  exact pair_nonneg h.endpoints.df h.rapid hr hl signSymbol_pos

theorem Classical.fractional (h : Classical β V g) (hb : 0 < β) (hu : β < 1) :
    Differentiable ℝ (diffusion β V) ∧ Integrable (lin (V 0) (diffusion β V)) ∧
      0 ≤ ∫ t, lin (V 0) (diffusion β V) t :=
  heat_nonneg hb hu h.heat h.estimates.int
    (integrated_le h.estimates fun _ _ hz => Jet.subharmonic h.harmonic hz)

theorem Classical.no_profile (h : Classical β V g)
    (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν) :
    ¬ ∀ t, residual β ν V g t = 0 :=
  h.endpoints.impossible (fun t => h.heat.pos 0 t le_rfl)
    (h.estimates.int 0 le_rfl) (inv_pos.mpr hb) hn h.pairing (h.fractional hb hu)

/-- At least one physical point in the open upper half-plane violates the
equation. Even arbitrary offsets that depend only on y cannot restore it. -/
theorem physical_exclusion (hc : Classical β V g)
    (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν)
    (hh : DifferentiableOn ℝ h (Ioi 0)) (hk : DifferentiableOn ℝ k (Ioi 0))
    (d : RFun) :
    ∃ x y : ℝ, 0 < y ∧ planarResidual β ν V g h k d x y ≠ 0 := by
  by_contra! he
  exact hc.no_profile hb hu hn (vanishes hc.endpoints hh hk he)

end DSQG.Fisher

