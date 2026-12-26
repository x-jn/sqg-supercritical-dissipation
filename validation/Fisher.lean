/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg.Fisher

open DSQG.Fisher Set

example : ∃ (V : Lift) (g : RFun), DSQG.Fisher.Classical (3/4) V g ∧
    plane (V 0) 0 1 1 = -(1/2) :=
  Pole.nonempty (by norm_num) (by norm_num)

example (ν : ℝ) (hn : 0 < ν) :
    ∃ x y : ℝ, 0 < y ∧ planarResidual (3/4) ν Pole.V Pole.g 0 0 0 x y ≠ 0 :=
  Pole.pole_defect (by norm_num) (by norm_num) hn.le

example {V : Lift} {g h k : RFun} (hc : DSQG.Fisher.Classical (3/4) V g)
    (hh : DifferentiableOn ℝ h (Ioi 0)) (hk : DifferentiableOn ℝ k (Ioi 0))
    (d : RFun) : ∃ x y : ℝ, 0 < y ∧ planarResidual (3/4) 1 V g h k d x y ≠ 0 :=
  physical_exclusion hc (by norm_num) (by norm_num) (by norm_num) hh hk d

example {V : ℝ → Lift} {g : Lift}
    (ht : ∀ s < 0, Temporal (traceAt V) s)
    (hc : ∀ s < 0, DSQG.Fisher.Classical (3/4) (V s) (g s))
    (hb : ∃ M : ℝ, ∃ᶠ s in Filter.atBot, energy (traceAt V) s ≤ M) :
    ∃ s < 0, ∃ x y : ℝ, 0 < y ∧ evolving (3/4) 1 V g 0 0 0 s x y ≠ 0 :=
  no_bounded_ancient (by norm_num) (by norm_num) (by norm_num) ht hc
    (fun _ _ => (differentiableOn_const (0:ℝ))) (fun _ _ => (differentiableOn_const (0:ℝ)))
    (fun _ _ _ _ => differentiableAt_const _) hb 0


#print axioms DSQG.Fisher.sector_response
#print axioms DSQG.Fisher.sector_cos_ne
#print axioms DSQG.Fisher.signSymbol_identity
#print axioms DSQG.Fisher.signSymbol_pos
#print axioms DSQG.Fisher.angle_twice
#print axioms DSQG.Fisher.Rapid.op2
#print axioms DSQG.Fisher.Polar.base_transform
#print axioms DSQG.Fisher.Polar.stream
#print axioms DSQG.Fisher.pair_nonneg
#print axioms DSQG.Fisher.Endpoints.law_identity
#print axioms DSQG.Fisher.Endpoints.law_integral
#print axioms DSQG.Fisher.Endpoints.impossible
#print axioms DSQG.Fisher.Jet.bochner
#print axioms DSQG.Fisher.Jet.radial_gain
#print axioms DSQG.Fisher.Jet.subharmonic
#print axioms DSQG.Fisher.Decay.convex
#print axioms DSQG.Fisher.Decay.anti
#print axioms DSQG.Fisher.integrated_le
#print axioms DSQG.Fisher.integrated_gain
#print axioms DSQG.Fisher.heat_nonneg
#print axioms DSQG.Fisher.difference
#print axioms DSQG.Fisher.vanishes
#print axioms DSQG.Fisher.plane_fractional
#print axioms DSQG.Fisher.Classical.pairing
#print axioms DSQG.Fisher.Classical.fractional
#print axioms DSQG.Fisher.Classical.no_profile
#print axioms DSQG.Fisher.physical_exclusion
#print axioms DSQG.Fisher.Temporal.differentiate
#print axioms DSQG.Fisher.energy_inequality
#print axioms DSQG.Fisher.evolution_reduction
#print axioms DSQG.Fisher.scaled_antitone
#print axioms DSQG.Fisher.ancient_growth
#print axioms DSQG.Fisher.no_bounded_ancient
#print axioms DSQG.Fisher.Pole.jets
#print axioms DSQG.Fisher.Pole.polar
#print axioms DSQG.Fisher.Pole.rapid_W
#print axioms DSQG.Fisher.Pole.rapid_center
#print axioms DSQG.Fisher.Pole.angle
#print axioms DSQG.Fisher.Pole.endpoints
#print axioms DSQG.Fisher.Pole.decay
#print axioms DSQG.Fisher.Pole.heat_regular
#print axioms DSQG.Fisher.Pole.admissible
#print axioms DSQG.Fisher.Pole.nonempty
#print axioms DSQG.Fisher.Pole.pole_defect
