/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact.BoxTests
public import Mathlib.Topology.Sequences

/-!
# Independent finite-dimensional tests for a single smooth singular datum

At stage j one may choose a new box and a completely new initial
trigonometric polynomial. Only the initial Sobolev energies through order j
are tested there. Each order has one common cap, fixed before the stages.
If the order-three energies attained in the box evolutions rise past j, a
subsequential limit of the initial data has a finite maximal smooth time.

These implications use exact solutions of finite systems. Verifying a
finite list of stages cannot discharge the universal quantifier over j.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace DSQG
open GalerkinBounds

/-- At every stage the initial bounds involve finitely many orders, with
the same cap for a fixed order in all stages where it is tested. -/
def IndependentBoxes (β ν S : ℝ) : Prop :=
  ∃ B : ℕ → ℕ, ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧ ∃ g : History,
    Galerkin β ν (g 0) n g S ∧
    (∀ m : ℕ, m ≤ j → sob m (g 0) < (B m : ℝ)) ∧
    ∃ t ∈ Icc 0 S, (j : ℝ) < sob 3 (g t)

namespace GalerkinLimit

variable {β ν S : ℝ} {F : ℕ → History} {P : ℕ → ℕ}

private theorem initial_bounds {B : ℕ → ℕ}
    (h : ∀ j m : ℕ, m ≤ j → sob m (F j 0) < (B m : ℝ)) :
    ∀ m, ∃ C, ∀ j, sob m (F j 0) ≤ C := by
  intro m
  refine ⟨max (B m : ℝ) (∑ j ∈ Finset.range m, sob m (F j 0)), ?_⟩
  intro j
  rcases le_or_gt m j with hj | hj
  · exact (h j m hj).le.trans (le_max_left _ _)
  · exact le_trans
      (Finset.single_le_sum (f := fun i => sob m (F i 0))
        (fun _ _ => sob_nonneg _ _) (Finset.mem_range.mpr hj)) (le_max_right _ _)

/-- Compactness of the initial coefficients. The limit is rapidly decreasing
by the common majorants and inherits conjugate symmetry and mean zero. -/
theorem initial_subsequence (hg : ∀ j, Galerkin β ν (F j 0) (P j) (F j) S)
    (h0 : ∀ m, ∃ C, ∀ j, sob m (F j 0) ≤ C) :
    ∃ a : Field, Datum a ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, Tendsto (fun j => F (φ j) 0 k) atTop (𝓝 (a k)) := by
  have hzero : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, (hg 0).pos.le⟩
  have hreal (j : ℕ) : RealMeanZero (F j 0) := (hg j).reality _ hzero
  have hr (j : ℕ) : Rapid (F j 0) := ((hg j).support 0 hzero) ▸ rapid_cut (P j) (F j 0)
  have hdom (m : ℕ) : ∃ b : Mode → ℝ, Summable b ∧
      ∀ j k, weight m k * ‖F j 0 k‖ ≤ b k := by
    obtain ⟨C, hc⟩ := h0 (m+4)
    refine ⟨_, summable_inv_weight.mul_right (Real.sqrt C), ?_⟩
    intro j k
    exact (mode_le_sob (hr j) m k).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hc j)) (inv_nonneg.mpr (weight_nonneg _ _)))
  obtain ⟨b, _, hd⟩ := hdom 0
  simp only [weight, pow_zero, one_mul] at hd
  have hc : IsCompact {a : Field | ∀ k, a k ∈ Metric.closedBall (0 : ℂ) (b k)} :=
    isCompact_pi_infinite (fun k => isCompact_closedBall _ _)
  have hm (j : ℕ) : F j 0 ∈ {a : Field | ∀ k, a k ∈ Metric.closedBall (0 : ℂ) (b k)} := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hd j k
  obtain ⟨a, _, φ, hφ, ha⟩ := hc.tendsto_subseq (x := fun j => F j 0) hm
  have hl (k : Mode) : Tendsto (fun j => F (φ j) 0 k) atTop (𝓝 (a k)) :=
    tendsto_pi_nhds.mp ha k
  refine ⟨a, ⟨⟨?_, ?_⟩, ?_⟩, φ, hφ, hl⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hl 0) tendsto_const_nhds
      (Eventually.of_forall fun j => (hreal (φ j)).1)
  · intro k
    exact tendsto_nhds_unique_of_eventuallyEq (hl (-k)) (hl k).star
      (Eventually.of_forall fun j => (hreal (φ j)).2 k)
  · intro m
    obtain ⟨c, hs, hmc⟩ := hdom m
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
      (fun k => ?_) hs
    exact le_of_tendsto ((hl k).norm.const_mul (weight m k))
      (Eventually.of_forall fun j => hmc (φ j) k)

/-- A growing sequence of independently initialized boxes forces singularity
for a fixed cluster point of the initial coefficients. Neither the times of
large energy nor the successive polynomials must be consistent. -/
theorem singular_cluster (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ j, Galerkin β ν (F j 0) (P j) (F j) S)
    (hP : Tendsto P atTop atTop) (h0 : ∀ m, ∃ C, ∀ j, sob m (F j 0) ≤ C)
    (hlarge : ∀ j : ℕ, ∃ t ∈ Icc 0 S, (j : ℝ) < sob 3 (F j t)) :
    ∃ a : Field, Datum a ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, Tendsto (fun j => F (φ j) 0 k) atTop (𝓝 (a k))) ∧
      ∃ T f, FiniteMaximal β ν a f T ∧ T ≤ S := by
  obtain ⟨a, ha, φ, hφ, hl⟩ := initial_subsequence hg h0
  have hfail : ¬ ∃ f, Solves β ν a f S := by
    rintro ⟨f, hf⟩
    have h0' (m : ℕ) : ∃ C, ∀ j, sob m (F (φ j) 0) ≤ C := by
      obtain ⟨C, hC⟩ := h0 m
      exact ⟨C, fun j => hC (φ j)⟩
    obtain ⟨M, hM⟩ := hf.galerkin_family_bound hb hu hn
      (A := fun j => F (φ j) 0) (P := P ∘ φ) (F := F ∘ φ)
      (fun j => hg (φ j)) (hP.comp hφ.tendsto_atTop) hl h0'
    obtain ⟨j, hj⟩ := exists_nat_gt M
    obtain ⟨t, ht, hgt⟩ := hlarge (φ j)
    have hle : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
    exact (hj.trans_le hle).not_ge (hgt.le.trans (hM j t ht))
  refine ⟨a, ha, ⟨φ, hφ, hl⟩, ?_⟩
  rcases continuation hb hu hn ha with ⟨f, hf⟩ | ⟨T, f, hf, _⟩
  · exact (hfail ⟨f, (hf S (hg 0).pos).1⟩).elim
  · exact ⟨T, f, hf, le_of_not_gt (fun hs => hfail ⟨f, hf.2.1 S (hg 0).pos hs⟩)⟩

end GalerkinLimit

/-- Exact reduction using independently initialized, finite-dimensional
unforced equations. The power, viscosity and time horizon are fixed. -/
theorem goalA_iff_independentBoxes {β ν S : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hS : 0 < S) :
    GoalA β ν ↔ IndependentBoxes β ν S := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := (goalA_iff_escapingBoxes hb hu hn hS).mp h
    choose B hB using fun m : ℕ => exists_nat_gt (sob m a)
    refine ⟨B, ?_⟩
    intro j
    obtain ⟨n, hj, hlarge⟩ := ((eventually_ge_atTop j).and (he j)).exists
    obtain ⟨g, hg⟩ := galerkin_exists hb hu hn ha n hS
    have h0 : Galerkin β ν (g 0) n g S :=
      ⟨hS, (hg.support 0 ⟨le_rfl, hS.le⟩).symm, hg.reality, hg.support, hg.ode⟩
    refine ⟨n, hj, g, h0, ?_, hlarge g hg⟩
    intro m _
    rw [hg.initial]
    exact (sob_cut_le ha.2 m n).trans_lt (hB m)
  · rintro ⟨B, h⟩
    choose P hp F hg ha hlarge using h
    have hP : Tendsto P atTop atTop := tendsto_atTop_mono hp tendsto_id
    obtain ⟨a, hd, _, T, f, hf, _⟩ :=
      GalerkinLimit.singular_cluster hb hu hn hg hP (GalerkinLimit.initial_bounds ha) hlarge
    exact ⟨a, hd, T, f, hf⟩

/-- For the global direction the finite test has a uniform interpretation.
For each sequence of caps there must be a single finite order j for which
the first j+1 bounds already control all trajectories in all boxes of size
at least j. No projective compatibility is required of the initial data. -/
theorem goalB_iff_uniform_test {β ν S : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hS : 0 < S) :
    GoalB β ν ↔ ∀ B : ℕ → ℕ, ∃ j : ℕ, ∀ n ≥ j, ∀ g : History,
      Galerkin β ν (g 0) n g S → (∀ m : ℕ, m ≤ j → sob m (g 0) < (B m : ℝ)) →
        ∀ t ∈ Icc 0 S, sob 3 (g t) ≤ (j : ℝ) := by
  constructor
  · intro hB B
    by_contra bad
    have hA : IndependentBoxes β ν S := by
      refine ⟨B, fun j => ?_⟩
      by_contra hx
      exact bad ⟨j, fun n hj g hg h0 t ht =>
        le_of_not_gt fun hgt => hx ⟨n, hj, g, hg, h0, t, ht, hgt⟩⟩
    exact (dichotomy hb hu hn).mp ((goalA_iff_independentBoxes hb hu hn hS).mpr hA) hB
  · intro h
    by_contra hB
    obtain ⟨B, hlarge⟩ := (goalA_iff_independentBoxes hb hu hn hS).mp
      ((dichotomy hb hu hn).mpr hB)
    obtain ⟨j, hj⟩ := h B
    obtain ⟨n, hjn, g, hg, h0, t, ht, hgt⟩ := hlarge j
    exact hgt.not_ge (hj n hjn g hg h0 t ht)

theorem problemA_iff_independentBoxes : ProblemA ↔ IndependentBoxes target 1 1 := by
  rw [problemA_iff_one]
  exact goalA_iff_independentBoxes (by norm_num [target]) (by norm_num [target]) one_pos one_pos

theorem problemB_iff_no_independentBoxes : ProblemB ↔ ¬ IndependentBoxes target 1 1 := by
  rw [← problemA_iff_independentBoxes, target_dichotomy, not_not]

theorem problemB_iff_uniform_test :
    ProblemB ↔ ∀ B : ℕ → ℕ, ∃ j : ℕ, ∀ n ≥ j, ∀ g : History,
      Galerkin target 1 (g 0) n g 1 → (∀ m : ℕ, m ≤ j → sob m (g 0) < (B m : ℝ)) →
        ∀ t ∈ Icc 0 1, sob 3 (g t) ≤ (j : ℝ) := by
  rw [problemB_iff_one]
  exact goalB_iff_uniform_test (by norm_num [target]) (by norm_num [target]) one_pos one_pos

end DSQG
