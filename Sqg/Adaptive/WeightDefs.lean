/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs
public import Sqg.Ladder.Weight
public import Sqg.Power.SumGeometric

/-! # The observation and its real-power consequence -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder
open Endpoint (scale scale_ge)
open Cascade.Wide (Z5 v5)

def pulse (J : ℕ) (a : Field) :=
  ∑ i ∈ Finset.Icc 0 J, base i * Real.sqrt (Z5 (scale (J-i)) a)

def logKernel (q N : ℝ) (k : Mode) :=
  if k = 0 then 0 else
    (16 + 2 * (Real.log N - Real.log (min (radius k) N)))^q *
      min (radius k) N ^ 5 / radius k

def lifted (q : ℝ) (J : ℕ) (k : Mode) :=
  ∑ i ∈ Finset.Icc 0 J, (base i)^q * v5 (scale (J-i)) k

def layered (q : ℝ) (J : ℕ) (a : Field) :=
  ∑ i ∈ Finset.Icc 0 J, (base i)^q * Z5 (scale (J-i)) a

end DSQG.Adaptive
