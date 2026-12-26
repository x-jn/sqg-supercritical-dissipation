/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact.Independent
public import Sqg.Compact.Smoothing

/-!
# One initial Sobolev bound suffices for the finite-dimensional tests

At a fixed positive horizon and positive viscosity, global smooth regularity
for every smooth datum is equivalent to boundedness of all Galerkin flows
on each bounded set of order-three initial data, uniformly over the boxes.
In the opposite direction, large growth in independent boxes yields a single
smooth singular datum as a cluster point of positive-time slices. No
regularity above order three is postulated uniformly at the initial time.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace DSQG
open GalerkinBounds

variable {β ν S δ M : ℝ} {n : ℕ} {a : Field} {f : History}

/-- The autonomous projected equation can be restarted at a regular slice. -/
theorem Galerkin.restart (hg : Galerkin β ν a n f S) (hδ : δ ∈ Ico 0 S) :
    Galerkin β ν (f δ) n (fun t => f (δ+t)) (S-δ) := by
  have hmap : MapsTo (fun t => δ+t) (Icc 0 (S-δ)) (Icc 0 S) := by
    intro t ht
    exact ⟨add_nonneg hδ.1 ht.1, by dsimp; linarith only [ht.2]⟩
  refine ⟨sub_pos.mpr hδ.2, ?_, fun _ ht => hg.reality _ (hmap ht),
    fun _ ht => hg.support _ (hmap ht), ?_⟩
  · simpa only [add_zero] using (hg.support δ ⟨hδ.1, hδ.2.le⟩).symm
  · intro t ht k
    have hd : HasDerivWithinAt (fun r => δ+r) 1 (Icc 0 (S-δ)) t :=
      (hasDerivWithinAt_id t _).const_add δ
    simpa only [Function.comp_def, one_smul] using (hg.ode _ (hmap ht) k).scomp t hd hmap

namespace GalerkinLimit
open GalerkinODE

variable {F : ℕ → History} {P : ℕ → ℕ}

private def boxCost (N : ℕ) : ℝ := ∑ k ∈ box N, weight 3 k ^ 2

private theorem fixed_box_bound (hg : Galerkin β ν a n f S) (hn : 0 ≤ ν)
    {N : ℕ} (hle : n ≤ N) (hm : sob 3 (f 0) ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    sob 3 (f t) ≤ boxCost N * M := by
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hg.pos.le⟩
  have hr : Rapid (f 0) := (hg.support 0 hz) ▸ rapid_cut n (f 0)
  have h0 : mass (f 0) ≤ M := by
    simpa only [mass, sob, weight, pow_zero, one_pow] using
      (sob_mono hr (by decide : 0 ≤ 3)).trans hm
  have hM := (hg.mass_antitone hn hz ht ht.1).trans h0
  have hc : 0 ≤ boxCost N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hc)
  change sob 3 (f t) ≤ boxCost N * mass (f t)
  rw [sob, mass, energy_box (hg.support _ ht), energy_box (hg.support _ ht), Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k hk
  rw [one_mul]
  have hc' : (n : ℤ) ≤ N := by exact_mod_cast hle
  have hk' : k ∈ box N :=
    mem_box.mpr ⟨(mem_box.mp hk).1.trans hc', (mem_box.mp hk).2.trans hc'⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k => weight 3 k ^ 2) (fun _ _ => sq_nonneg _) hk')
    (sq_nonneg _)

/-- The mass identity forces the cutoffs to tend to infinity under this
growth test, so a lower bound on the stage-dependent cutoff is redundant. -/
theorem cutoffs_tendsto (hn : 0 ≤ ν)
    (hg : ∀ j, Galerkin β ν (F j 0) (P j) (F j) S)
    (hm : ∀ j, sob 3 (F j 0) ≤ M)
    (hlarge : ∀ j : ℕ, ∃ t ∈ Icc 0 S, (j : ℝ) < sob 3 (F j t)) :
    Tendsto P atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  obtain ⟨i, hi⟩ := exists_nat_gt (boxCost N * M)
  filter_upwards [eventually_ge_atTop i] with j hj
  by_contra! h
  obtain ⟨t, ht, hgt⟩ := hlarge j
  exact (hi.trans_le (by exact_mod_cast hj : (i : ℝ) ≤ j)).not_ge
    (hgt.le.trans (fixed_box_bound (hg j) hn h.le (hm j) ht))

/-- A single smooth singular datum from bounded order-three initial energy.
It is a subsequential limit at a fixed strictly positive time, and its
lifespan is at most the remaining time. -/
theorem singular_cluster_after (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ j, Galerkin β ν (F j 0) (P j) (F j) S)
    (hm : ∀ j, sob 3 (F j 0) ≤ M)
    (hlarge : ∀ j : ℕ, ∃ t ∈ Icc 0 S, (j : ℝ) < sob 3 (F j t)) :
    ∃ δ ∈ Ioo 0 S, ∃ a : Field, Datum a ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, Tendsto (fun j => F (φ j) δ k) atTop (𝓝 (a k))) ∧
      ∃ T f, FiniteMaximal β ν a f T ∧ T ≤ S-δ := by
  have hS := (hg 0).pos
  have hP := cutoffs_tendsto hn.le hg hm hlarge
  let N := Real.sqrt (|M| + 1)
  have hN : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hn2 : M ≤ N^2 := by
    rw [show N^2 = |M| + 1 from Real.sq_sqrt (by positivity)]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  let δ := min (S/2) (min 1 (duration N))
  have hs : 0 < δ := lt_min (half_pos hS) (lt_min one_pos (duration_pos hN))
  have hδ : δ < S := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hS)
  have h1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hD : δ ≤ duration N := (min_le_right _ _).trans (min_le_right _ _)
  have hshort (j) := shorten (hg j) (show δ ∈ Ioc 0 S from ⟨hs, hδ.le⟩)
  have hlow (j) : ∀ t ∈ Icc 0 δ, sob 3 (F j t) ≤ 3*N^2 := by
    intro t ht
    have hr : Rapid (F j 0) := ((hg j).support 0 ⟨le_rfl, hS.le⟩) ▸ rapid_cut (P j) (F j 0)
    exact low_bound (hshort j) hn.le hN hD hr ((hm j).trans hn2) ht
  obtain ⟨i, hi⟩ := exists_nat_gt (3*N^2)
  let ψ := fun j : ℕ => j+i
  let G : ℕ → History := fun j t => F (ψ j) (δ+t)
  have hψ : StrictMono ψ := fun _ _ h => Nat.add_lt_add_right h i
  have hG (j) : Galerkin β ν (G j 0) (P (ψ j)) (G j) (S-δ) := by
    simpa only [G, add_zero] using (hg (ψ j)).restart (show δ ∈ Ico 0 S from ⟨hs.le, hδ⟩)
  have h0 (m) : ∃ C, ∀ j, sob m (G j 0) ≤ C := by
    obtain ⟨C, hc⟩ := smoothing_at hb hn hs h1 (3*N^2) m
    exact ⟨C, fun j => by simpa only [G, add_zero] using hc (hshort (ψ j)) (hlow (ψ j))⟩
  have hbig (j : ℕ) : ∃ t ∈ Icc 0 (S-δ), (j : ℝ) < sob 3 (G j t) := by
    obtain ⟨t, ht, hgt⟩ := hlarge (ψ j)
    have ht' : δ < t := by
      by_contra! hle
      have hge : (i : ℝ) ≤ ψ j := by exact_mod_cast Nat.le_add_left i j
      exact (hi.trans_le hge).not_ge (hgt.le.trans (hlow _ _ ⟨ht.1, hle⟩))
    refine ⟨t-δ, ⟨sub_nonneg.mpr ht'.le, sub_le_sub_right ht.2 _⟩, ?_⟩
    simpa only [G, show δ+(t-δ) = t by ring] using
      lt_of_le_of_lt (by exact_mod_cast hψ.id_le j : (j : ℝ) ≤ ψ j) hgt
  obtain ⟨a, ha, ⟨φ, hφ, hl⟩, he⟩ := singular_cluster hb hu hn (P := P ∘ ψ)
    hG (hP.comp hψ.tendsto_atTop) h0 hbig
  refine ⟨δ, ⟨hs, hδ⟩, a, ha, ⟨ψ ∘ φ, hψ.comp hφ, ?_⟩, he⟩
  simpa only [Function.comp_def, G, add_zero] using hl

end GalerkinLimit

/-- Only two natural-number quantifiers are needed before choosing a
finite-dimensional experiment. The initial polynomial can vary freely
from one experiment to the next, subject to one order-three energy cap. -/
def BoxGrowth (β ν S : ℝ) : Prop :=
  ∃ M : ℕ, ∀ j : ℕ, ∃ n : ℕ, ∃ g : History, Galerkin β ν (g 0) n g S ∧
    sob 3 (g 0) ≤ (M : ℝ) ∧ ∃ t ∈ Icc 0 S, (j : ℝ) < sob 3 (g t)

/-- Uniform boundedness of the projected unforced flows on each bounded
initial set, with a common upper bound for all cutoffs and all test times. -/
def UniformBoxes (β ν S : ℝ) : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ n : ℕ, ∀ g : History, Galerkin β ν (g 0) n g S →
    sob 3 (g 0) ≤ (M : ℝ) → ∀ t ∈ Icc 0 S, sob 3 (g t) ≤ (K : ℝ)

theorem boxGrowth_iff_not_uniformBoxes : BoxGrowth β ν S ↔ ¬ UniformBoxes β ν S := by
  constructor
  · rintro ⟨M, h⟩ hU
    obtain ⟨K, hK⟩ := hU M
    obtain ⟨n, g, hg, hm, t, ht, hgt⟩ := h K
    exact hgt.not_ge (hK n g hg hm t ht)
  · intro h
    by_contra hn
    apply h
    intro M
    by_contra hf
    apply hn
    refine ⟨M, fun j => ?_⟩
    by_contra hx
    exact hf ⟨j, fun n g hg hm t ht =>
      le_of_not_gt fun hgt => hx ⟨n, g, hg, hm, t, ht, hgt⟩⟩

/-- The phase space in this test is one bounded order-three ball in
arbitrarily large boxes. Cutoff growth follows from the mass law. -/
theorem goalA_iff_boxGrowth (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hS : 0 < S) :
    GoalA β ν ↔ BoxGrowth β ν S := by
  constructor
  · intro hA
    obtain ⟨a, ha, he⟩ := (goalA_iff_escapingBoxes hb hu hn hS).mp hA
    obtain ⟨M, hM⟩ := exists_nat_gt (sob 3 a)
    refine ⟨M, fun j => ?_⟩
    obtain ⟨n, hlarge⟩ := (he j).exists
    obtain ⟨g, hg⟩ := galerkin_exists hb hu hn ha n hS
    have hg' : Galerkin β ν (g 0) n g S :=
      ⟨hS, (hg.support 0 ⟨le_rfl, hS.le⟩).symm, hg.reality, hg.support, hg.ode⟩
    refine ⟨n, g, hg', ?_, hlarge g hg⟩
    rw [hg.initial]
    exact (sob_cut_le ha.2 3 n).trans hM.le
  · rintro ⟨M, h⟩
    choose P F hg hm hlarge using h
    obtain ⟨_, _, a, ha, _, T, f, hf, _⟩ :=
      GalerkinLimit.singular_cluster_after hb hu hn hg hm hlarge
    exact ⟨a, ha, T, f, hf⟩

/-- No quantitative uniform hypothesis on the smooth solutions is required
on the left-hand side. Positive viscosity is used to get the uniform result
on the right by compactness at a strictly positive time. -/
theorem goalB_iff_uniformBoxes (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hS : 0 < S) :
    GoalB β ν ↔ UniformBoxes β ν S := by
  rw [← not_iff_not, ← dichotomy hb hu hn, ← boxGrowth_iff_not_uniformBoxes,
    goalA_iff_boxGrowth hb hu hn hS]

theorem problemA_iff_boxGrowth : ProblemA ↔ BoxGrowth target 1 1 := by
  rw [problemA_iff_one]
  exact goalA_iff_boxGrowth (by norm_num [target]) (by norm_num [target]) one_pos one_pos

theorem problemB_iff_uniformBoxes : ProblemB ↔ UniformBoxes target 1 1 := by
  rw [problemB_iff_one]
  exact goalB_iff_uniformBoxes (by norm_num [target]) (by norm_num [target]) one_pos one_pos

end DSQG
