/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Floor

/-!
# Budgeting all the changes of cutoff

All prices below depend only on the given orbit at the observation,
or on finite sums sampled on that orbit. The conditions on the barriers
are derived from the one-time observation.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span span_pos slack)

abbrev Barrier := ℕ → ℝ

def factor (β : ℝ) := Real.exp (2 * span β)
def cap (β : ℝ) := 1 / (256 * factor β)
def rho (β : ℝ) := 1 / (1024 * span β)
def ampl : ℝ := 524288
def toll (β : ℝ) := ampl ^ 2 * factor β / rho β
def quote (β s : ℝ) := 128 * unitCost β * Real.exp (32 * factor β * s)
def ceiling (β : ℝ) := 128 * unitCost β * Real.exp 1
def startCost (β : ℝ) := (1 + 2 * (ceiling β * factor β) ^ β) * span β

variable (p : Frame)
def observation := ∑ i ∈ Finset.Icc 0 p.J, base i * Real.sqrt (p.h i 0)
def hill (δ : ℝ) (i : ℕ) :=
  (∑ j ∈ Finset.Icc 0 p.J, (1/2 : ℝ) ^ (i - j + (j - i)) *
    (base j ^ 2 * bar δ j + base j * Real.sqrt (p.h j 0))) / base i ^ 2

variable (B : Barrier)
def regular : Prop :=
  (∀ i ≤ p.J, 0 < B i) ∧
  (∀ i < p.J, B i ≤ 4 * B (i+1) ∧ B (i+1) ≤ 2 * B i)

def held (m : ℕ) (z : ℝ) : Prop := ∀ i ∈ Icc m p.J, p.h i z ≤ B i
def light : Prop :=
  regular p B ∧
  (∑ i ∈ Finset.Icc 0 p.J, Real.sqrt (B i)) ≤ min (slack p.β) (1/33554432)

def cost (m : ℕ) :=
  ampl * Real.sqrt (B m) + toll p.β *
    ∑ i ∈ Finset.Ico m p.J, ((i:ℝ)+1) * B i

def due (m : ℕ) := 128 * span p.β * ∑ i ∈ Finset.Icc m p.J, cost p B i
def speed (i : ℕ) := 2 * ((p.M i)^p.β / p.N^p.β)
def part (i : ℕ) (z : ℝ) := Real.exp (-(speed p i) * z) * p.diff i z / B i
def bill (m : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.Ico m p.J, (2 - (m:ℝ) / ((i:ℝ)+1)) * part p B i z
def feePart (m : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.Ico m p.J, part p B i z / ((i:ℝ)+1)
def remain (m : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.Ico m p.J, (2 - ((m:ℝ)+1) / ((i:ℝ)+1)) * part p B i z

def pot (m : ℕ) (z : ℝ) := bill p B m z + due p B m
def allowance (m : ℕ) (z : ℝ) := 2 * cost p B m + 2 * rho p.β * feePart p B m z
def exitPrice (m : ℕ) (z : ℝ) :=
  quote p.β (pot p B (m+1) z) * (1 + 32 * factor p.β * part p B m z)

def prepared : Prop :=
  light p B ∧
  (∀ i ≤ p.J, p.h i 0 < B i / 2) ∧
  Real.exp (startCost p.β) * p.h 0 0 < B 0 ∧
  pot p B 0 0 ≤ cap p.β / 2

theorem factor_ge {β : ℝ} (hb : 0 < β) : 1 ≤ factor β :=
  Real.one_le_exp (mul_nonneg (by norm_num) (span_pos hb).le)
theorem factor_pos (β : ℝ) : 0 < factor β := Real.exp_pos _
theorem cap_pos (β : ℝ) : 0 < cap β := by unfold cap; have := factor_pos β; positivity
theorem rho_pos {β : ℝ} (hb : 0 < β) : 0 < rho β := by
  unfold rho; have := span_pos hb; positivity
theorem ampl_pos : 0 < ampl := by unfold ampl; norm_num
theorem toll_pos {β : ℝ} (hb : 0 < β) : 0 < toll β :=
  div_pos (mul_pos (pow_pos ampl_pos _) (factor_pos _)) (rho_pos hb)
end DSQG.Adaptive
