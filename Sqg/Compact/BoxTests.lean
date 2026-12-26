/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact.Criterion
public import Sqg.Local

/-!
# Fixed-horizon tests for the two main problems

At a fixed positive coefficient, every positive testing horizon is equivalent
for the existence question over all data. This uses restarting near a putative
finite maximal endpoint, which changes the datum and keeps the equation fixed.
Every box in the tests below has an actual Galerkin solution for the tested data.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace DSQG

/-- A single bound and arbitrarily large box sizes. Both the size and the
trajectory can be chosen afresh at each stage. -/
def BoundedBoxes (β ν : ℝ) (a : Field) (S : ℝ) : Prop :=
  ∃ M : ℝ, ∃ᶠ n in atTop, ∃ g : History, Galerkin β ν a n g S ∧
    ∀ t ∈ Icc 0 S, sob 3 (g t) ≤ M

/-- At any fixed threshold all large boxes must exceed the threshold. -/
def EscapingBoxes (β ν : ℝ) (a : Field) (S : ℝ) : Prop :=
  ∀ M : ℝ, ∀ᶠ n in atTop, ∀ g : History, Galerkin β ν a n g S →
    ∃ t ∈ Icc 0 S, M < sob 3 (g t)

variable {β ν S : ℝ} {a : Field}

theorem escapingBoxes_iff : EscapingBoxes β ν a S ↔ ¬ BoundedBoxes β ν a S := by
  unfold EscapingBoxes BoundedBoxes
  constructor
  · rintro he ⟨M, hM⟩
    obtain ⟨n, ⟨g, hg, h⟩, h'⟩ := (hM.and_eventually (he M)).exists
    obtain ⟨t, ht, hgt⟩ := h' g hg
    exact hgt.not_ge (h t ht)
  · intro h M
    have hn : ∀ᶠ n in atTop, ¬ ∃ g : History, Galerkin β ν a n g S ∧
        ∀ t ∈ Icc 0 S, sob 3 (g t) ≤ M :=
      not_not.mp (fun hM => h ⟨M, hM⟩)
    filter_upwards [hn] with n hbad
    intro g hg
    by_contra hx
    exact hbad ⟨g, hg, fun t ht => le_of_not_gt (fun hgt => hx ⟨t, ht, hgt⟩)⟩

theorem boundedBoxes_iff_solves (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Datum a) (hS : 0 < S) :
    BoundedBoxes β ν a S ↔ ∃ f, Solves β ν a f S := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN, hc⟩ := extraction_of_frequently_atTop hM
    choose F hg hm using hc
    obtain ⟨u, htop⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have h := GalerkinLimit.majorants hg ha.2 hn.le hm
    obtain ⟨f, hf, _⟩ := solves_of_galerkin_sizes hg h u (hN.tendsto_atTop.mono_left htop)
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    choose F hg using fun n => galerkin_exists hb hu hn ha n hS
    obtain ⟨M, hM⟩ := hf.galerkin_bound hb hu hn hg
    exact ⟨M, (Eventually.of_forall fun n => ⟨F n, hg n, hM n⟩).frequently⟩

/-- No time scaling occurs. The new datum is a regular slice of the
finite maximal history, so a fresh solution of length S could be appended. -/
theorem goalA_iff_fails_by (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hS : 0 < S) :
    GoalA β ν ↔ ∃ a, Datum a ∧ ¬ ∃ f, Solves β ν a f S := by
  constructor
  · rintro ⟨a, _, T, f, hf⟩
    let s := T - min S T / 2
    have hs : 0 < s := sub_pos.mpr ((half_lt_self (lt_min hS hf.1)).trans_le (min_le_right _ _))
    have hst : s < T := sub_lt_self T (half_pos (lt_min hS hf.1))
    have hts : T ≤ s + S := by
      unfold s
      linarith only [min_le_left S T, hS]
    have h := hf.2.1 s hs hst
    have hend : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
    exact ⟨f s, ⟨h.reality _ hend, h.rapid.atTime hend⟩,
      fun ⟨_, hg⟩ => (hf.2.2 _ _ (h.append hg)).1.not_ge hts⟩
  · rintro ⟨a, ha, h⟩
    rcases continuation hb hu hn ha with ⟨f, hf⟩ | ⟨T, f, hf, _⟩
    · exact (h ⟨f, (hf S hS).1⟩).elim
    · exact ⟨a, ha, T, f, hf⟩

/-- Equivalent finite-dimensional condition for the existence of a
finite maximal solution. The datum is the same at every box size. -/
theorem goalA_iff_escapingBoxes (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hS : 0 < S) :
    GoalA β ν ↔ ∃ a, Datum a ∧ EscapingBoxes β ν a S := by
  rw [goalA_iff_fails_by hb hu hn hS]
  exact exists_congr fun _ => and_congr_right fun ha => by
    rw [escapingBoxes_iff, boundedBoxes_iff_solves hb hu hn ha hS]

/-- Equivalent finite-dimensional condition for global regularity. The
bound need not be uniform over initial data. -/
theorem goalB_iff_boundedBoxes (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hS : 0 < S) :
    GoalB β ν ↔ ∀ a, Datum a → BoundedBoxes β ν a S := by
  constructor
  · intro h a ha
    obtain ⟨f, hf⟩ := h a ha
    exact (boundedBoxes_iff_solves hb hu hn ha hS).mpr ⟨f, (hf S hS).1⟩
  · intro h
    by_contra hnB
    obtain ⟨a, ha, he⟩ := (goalA_iff_escapingBoxes hb hu hn hS).mp
      ((dichotomy hb hu hn).mpr hnB)
    exact escapingBoxes_iff.mp he (h a ha)

/-- The fixed target admits a test at coefficient one and horizon one. -/
theorem problemA_iff_escapingBoxes :
    ProblemA ↔ ∃ a, Datum a ∧ EscapingBoxes target 1 a 1 := by
  rw [problemA_iff_one]
  exact goalA_iff_escapingBoxes (by norm_num [target]) (by norm_num [target]) one_pos one_pos

theorem problemB_iff_boundedBoxes :
    ProblemB ↔ ∀ a, Datum a → BoundedBoxes target 1 a 1 := by
  rw [problemB_iff_one]
  exact goalB_iff_boundedBoxes (by norm_num [target]) (by norm_num [target]) one_pos one_pos

end DSQG
