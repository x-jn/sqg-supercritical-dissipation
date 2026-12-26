/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact.Bounds
public import Sqg.Compact.Persistence
public import Sqg.Uniqueness
public import Sqg.Lifespan

/-!
# A two-sided Galerkin criterion for the closed smooth lifespan

The order-three Sobolev energy is controlled uniformly in every box on any
interval of classical existence. Conversely a uniform bound in just a
subsequence of arbitrarily large boxes produces a classical solution.
Consequently at or after a finite maximal time the largest energy before the
specified horizon exceeds any fixed threshold in *all* sufficiently large
boxes. The occurrence of this divergence remains open.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace DSQG
open GalerkinBounds GalerkinLimit

variable {β ν S T : ℝ} {a : Field} {F : ℕ → History} {f : History}

private theorem datum_rapid (hf : Solves β ν a f S) : Rapid a := by
  rw [← hf.initial]
  exact hf.rapid.atTime ⟨le_rfl, hf.pos.le⟩

theorem Solves.galerkin_prefix_limit (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {A : ℕ → Field} {P : ℕ → ℕ} (hg : ∀ n, Galerkin β ν (A n) (P n) (F n) S)
    (hP : Tendsto P atTop atTop) (hA : ∀ k, Tendsto (fun n => A n k) atTop (𝓝 (a k)))
    (h0 : ∀ m, ∃ C, ∀ n, sob m (F n 0) ≤ C)
    {M : ℝ} (hM : ∀ n t, t ∈ Icc 0 S → sob 3 (F n t) ≤ M)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Tendsto (fun n => sob m (F n t)) atTop (𝓝 (sob m (f t))) := by
  have h := majorants_varying hg h0 hn.le hM
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hlu
  obtain ⟨g, hsol, hl⟩ := solves_of_galerkin_varying hg h u
    (hP.mono_left hlu) (fun k => (hA k).mono_left hlu)
  obtain ⟨b, hs, hd⟩ := h m
  rw [← hf.unique hb hu hn g hsol ht]
  exact sob_limit (A := fun n => F n t) m hs (fun n => hd n t ht) (hl t ht)

/-- A solution from the limit datum controls all the approximating boxes.
The data in distinct boxes need not agree on their common frequencies. -/
theorem Solves.galerkin_family_bound (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {A : ℕ → Field} {P : ℕ → ℕ} (hg : ∀ n, Galerkin β ν (A n) (P n) (F n) S)
    (hP : Tendsto P atTop atTop) (hA : ∀ k, Tendsto (fun n => A n k) atTop (𝓝 (a k)))
    (h0 : ∀ m, ∃ C, ∀ n, sob m (F n 0) ≤ C) :
    ∃ M : ℝ, ∀ n t, t ∈ Icc 0 S → sob 3 (F n t) ≤ M := by
  obtain ⟨B, hB⟩ := sob_upper hf.rapid 3
  obtain ⟨C, hC⟩ := h0 3
  let N := Real.sqrt (max |B| |C| + 1)
  have hN : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hlt (t : ℝ) (ht : t ∈ Icc 0 S) : sob 3 (f t) < N^2 := by
    rw [show N^2 = max |B| |C| + 1 from Real.sq_sqrt (by positivity)]
    exact lt_of_le_of_lt ((hB t ht).trans ((le_abs_self B).trans (le_max_left _ _))) (lt_add_one _)
  refine persist (E := fun n t => sob 3 (F n t)) (rate_pos 3) hN
    (fun _ _ _ => sob_nonneg _ _) (fun n => differential (hg n) hn.le 3) ?_ ?_
  · intro n
    rw [show N^2 = max |B| |C| + 1 from Real.sq_sqrt (by positivity)]
    exact (hC n).trans (((le_abs_self C).trans (le_max_right _ _)).trans (lt_add_one _).le)
  · rintro t ht ⟨M, hM⟩
    have hconv := Solves.galerkin_prefix_limit (hf.shorten ht.1 ht.2) hb hu hn
      (F := F) (fun n => GalerkinLimit.shorten (hg n) ht) hP hA h0 hM 3
      (show t ∈ Icc 0 t from ⟨ht.1.le, le_rfl⟩)
    exact (hconv.eventually (gt_mem_nhds (hlt t ⟨ht.1.le, ht.2⟩))).mono
      (fun _ h => le_of_lt h)

private theorem fixed_initial (hf : Solves β ν a f S)
    (hg : ∀ n, Galerkin β ν a n (F n) S) :
    ∀ m, ∃ C, ∀ n, sob m (F n 0) ≤ C := by
  intro m
  refine ⟨sob m a, fun n => ?_⟩
  rw [(hg n).initial]
  exact sob_cut_le (datum_rapid hf) _ _

/-- Necessity in the Galerkin criterion. The time steps are fixed using
only a bound for the reference classical solution. The compactness argument
at each step removes any dependence of their length on the previous box
estimates. -/
theorem Solves.galerkin_bound (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) :
    ∃ M : ℝ, ∀ n t, t ∈ Icc 0 S → sob 3 (F n t) ≤ M :=
  hf.galerkin_family_bound hb hu hn (A := fun _ => a) (P := id) hg tendsto_id
    (fun _ => tendsto_const_nhds) (fixed_initial hf hg)

/-- Convergence of every Sobolev energy at every time, including the final
time of a classical closed history. -/
theorem Solves.galerkin_sob_tendsto (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Tendsto (fun n => sob m (F n t)) atTop (𝓝 (sob m (f t))) := by
  obtain ⟨M, hM⟩ := hf.galerkin_bound hb hu hn hg
  exact hf.galerkin_prefix_limit hb hu hn (A := fun _ => a) (P := id) hg tendsto_id
    (fun _ => tendsto_const_nhds) (fixed_initial hf hg) hM m ht

/-- Existence on the closed interval is equivalent to a bound uniform in
both time and box size. -/
theorem solves_iff_galerkin_bounded (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Rapid a) (hg : ∀ n, Galerkin β ν a n (F n) S) :
    (∃ f, Solves β ν a f S) ↔
      ∃ M : ℝ, ∀ n t, t ∈ Icc 0 S → sob 3 (F n t) ≤ M := by
  constructor
  · rintro ⟨f, hf⟩
    exact hf.galerkin_bound hb hu hn hg
  · rintro ⟨M, hM⟩
    exact solves_of_galerkin_subsequence hg ha hn.le (M := M)
      (Eventually.of_forall hM).frequently

/-- Breakdown through S requires escape in every sufficiently large box,
even though each finite-dimensional solution can stay smooth. -/
theorem not_solves_iff_galerkin_diverges (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Rapid a) (hg : ∀ n, Galerkin β ν a n (F n) S) :
    (¬ ∃ f, Solves β ν a f S) ↔
      ∀ M : ℝ, ∀ᶠ n in atTop, ∃ t ∈ Icc 0 S, M < sob 3 (F n t) := by
  constructor
  · intro h M
    by_contra hbad
    apply h
    refine solves_of_galerkin_subsequence hg ha hn.le (M := M) ?_
    apply frequently_atTop.mpr
    intro j
    by_contra hx
    apply hbad
    filter_upwards [eventually_ge_atTop j] with n hn'
    by_contra hy
    exact hx ⟨n, hn', fun t ht => le_of_not_gt fun hgt => hy ⟨t, ht, hgt⟩⟩
  · rintro h ⟨f, hf⟩
    obtain ⟨M, hM⟩ := hf.galerkin_bound hb hu hn hg
    obtain ⟨n, t, ht, hgt⟩ := (h M).exists
    exact hgt.not_ge (hM n t ht)

/-- For a given finite maximal solution, the endpoint itself is on the
divergence side of the box criterion. -/
theorem FiniteMaximal.galerkin_diverges_iff (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) :
    (∀ M : ℝ, ∀ᶠ n in atTop, ∃ t ∈ Icc 0 S, M < sob 3 (F n t)) ↔ T ≤ S := by
  have ha := datum_rapid (hf.2.1 (T/2) (half_pos hf.1) (half_lt_self hf.1))
  rw [← not_solves_iff_galerkin_diverges hb hu hn ha hg]
  exact ⟨fun h => le_of_not_gt (fun hst => h ⟨f, hf.2.1 S (hg 0).pos hst⟩),
    fun h ⟨_, hs⟩ => (hf.2.2 S _ hs).1.not_ge h⟩

end DSQG
