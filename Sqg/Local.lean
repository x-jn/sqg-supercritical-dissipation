/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE
public import Sqg.GalerkinBounds
public import Sqg.Compact
public import Sqg.Uniqueness
public import Sqg.Lifespan
public import Sqg.Scaling

/-! # Local theory and the actual alternatives for dissipative SQG -/

@[expose] public section
noncomputable section
namespace DSQG
open Filter Set Topology

variable {β ν : ℝ}

/-- Common existence on any bounded set of order-five energies. -/
theorem uniform_local (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ a : Field, Datum a → sob 5 a ≤ M → ∃ f, Solves β ν a f S := by
  obtain ⟨S, hS, h⟩ := galerkin_bounds hb hu hn M
  refine ⟨S, hS, fun a ha hM => ?_⟩
  choose F hg using fun n => galerkin_exists hb hu hn ha n hS
  exact solves_of_galerkin hb hu hn hg (h a ha hM F hg)

theorem local_theory (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    LocalTheory β ν := by
  intro a ha
  obtain ⟨S, _, h⟩ := uniform_local hb hu hn (sob 5 a)
  obtain ⟨f, hf⟩ := h a ha le_rfl
  exact ⟨S, f, hf, hf.unique hb hu hn⟩

theorem continuation (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {a : Field} (ha : Datum a) :
    (∃ f, Global β ν a f) ∨ ∃ T f, FiniteMaximal β ν a f T ∧
      Tendsto (fun t => sob 5 (f t)) (𝓝[<] T) atTop :=
  lifespan_alternative (uniform_local hb hu hn) (fun h => h.unique hb hu hn) ha

theorem FiniteMaximal.blowup {a : Field} {f : History} {T : ℝ}
    (h : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    Tendsto (fun t => sob 5 (f t)) (𝓝[<] T) atTop :=
  FiniteMaximal.sob_tendsto (uniform_local hb hu hn) h

theorem dichotomy (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    GoalA β ν ↔ ¬ GoalB β ν :=
  goalA_iff_not_goalB (uniform_local hb hu hn) (fun h => h.unique hb hu hn)

/-- This equivalence makes no selection between the two alternatives. -/
theorem target_dichotomy : ProblemA ↔ ¬ ProblemB := by
  rw [problemA_iff_one, problemB_iff_one]
  exact dichotomy (by norm_num [target]) (by norm_num [target]) one_pos

end DSQG
