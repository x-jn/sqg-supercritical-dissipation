/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Monotone
public import Sqg.Fisher.PoleAngle
public import Sqg.Fisher.PoleDecay
public import Sqg.Fisher.PoleEnds
public import Sqg.Fisher.PoleHeat
public import Sqg.Fisher.PoleJet
public import Sqg.Fisher.PoleRapid
public import Sqg.Fisher.PoleSector

/-!
# Nonempty regularity class and actual applications

The pole profile is a nonzero admissible input for every strictly supercritical
positive exponent. It has a nonzero defect for every transverse offset.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

open Set

theorem admissible {β : ℝ} (hb : 0 < β) (hu : β < 1) : Classical β V g :=
  ⟨endpoints, rapid_center, ⟨1, W, U, Q, polar angle rapid_W⟩,
    heat_regular hb hu, jets, decay⟩

theorem nonempty {β : ℝ} (hb : 0 < β) (hu : β < 1) :
    ∃ (A : Lift) (p : RFun), Classical β A p ∧ plane (A 0) 0 1 1 = -(1/2) := by
  refine ⟨V, g, admissible hb hu, ?_⟩
  norm_num [plane, V, D]

theorem pole_defect {β ν : ℝ} (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν) :
    ∃ x y : ℝ, 0 < y ∧ planarResidual β ν V g 0 0 0 x y ≠ 0 :=
  physical_exclusion (admissible hb hu) hb hu hn (differentiableOn_const (0:ℝ))
    (differentiableOn_const (0:ℝ)) 0

end DSQG.Fisher.Pole

