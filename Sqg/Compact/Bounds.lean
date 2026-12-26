/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact
public import Sqg.GalerkinBounds

/-!
# Compactness from a single uniform Sobolev bound

The order-three bound need only hold on an unbounded set of box sizes. That
bound propagates every higher order via the tame Sobolev estimate, after
which compactness yields a classical solution on the same closed interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace DSQG
namespace GalerkinLimit
open GalerkinBounds

variable {β ν S M : ℝ} {a : Field} {F : ℕ → History} {N : ℕ → ℕ}

/-- The initial coefficients may vary from one box to the next. -/
theorem majorants_varying {A : ℕ → Field}
    (hg : ∀ n, Galerkin β ν (A n) (N n) (F n) S)
    (h0 : ∀ m, ∃ C, ∀ n, sob m (F n 0) ≤ C) (hn : 0 ≤ ν)
    (hM : ∀ n t, t ∈ Icc 0 S → sob 3 (F n t) ≤ M) (m : ℕ) :
    ∃ b : Mode → ℝ, Summable b ∧ ∀ n t,
      t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k := by
  let l := m + 4
  let K := rate l * Real.sqrt M
  obtain ⟨C, hC⟩ := h0 l
  let B := Real.sqrt (C * Real.exp (K * S))
  have hk : 0 ≤ K := mul_nonneg (rate_pos l).le (Real.sqrt_nonneg _)
  refine ⟨_, summable_inv_weight.mul_right B, ?_⟩
  intro n t ht k
  have hr : Rapid (F n t) := ((hg n).support t ht) ▸ rapid_cut (N n) (F n t)
  refine (mode_le_sob hr m k).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (inv_nonneg.mpr (weight_nonneg _ _)))
  have hd : ∀ s ∈ Icc 0 S, ∃ d,
      HasDerivWithinAt (fun r => sob l (F n r)) d (Icc 0 S) s ∧ d ≤ K * sob l (F n s) := by
    intro s hs
    obtain ⟨d, h, hd⟩ := differential (hg n) hn l s hs
    exact ⟨d, h, hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM n s hs)) (rate_pos l).le)
      (sob_nonneg _ _))⟩
  refine (gronwall (E := fun r => sob l (F n r)) hd ht).trans ?_
  exact mul_le_mul (hC n)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk))
    (Real.exp_pos _).le ((sob_nonneg _ _).trans (hC n))

/-- Arbitrary box sizes, with the same initial datum projected onto each box. -/
theorem majorants (hg : ∀ n, Galerkin β ν a (N n) (F n) S)
    (ha : Rapid a) (hn : 0 ≤ ν)
    (hM : ∀ n t, t ∈ Icc 0 S → sob 3 (F n t) ≤ M) (m : ℕ) :
    ∃ b : Mode → ℝ, Summable b ∧ ∀ n t,
      t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k := by
  refine majorants_varying (A := fun _ => a) hg ?_ hn hM m
  intro r
  refine ⟨sob r a, fun n => ?_⟩
  rw [(hg n).initial]
  exact sob_cut_le ha r _

private theorem square_majorant {b : Mode → ℝ} (hb : Summable b) {m : ℕ}
    (h : ∀ k, weight m k * ‖a k‖ ≤ b k) (k : Mode) :
    weight m k ^ 2 * ‖a k‖ ^ 2 ≤ b k * (∑' j, b j) := by
  have hp (j : Mode) := mul_nonneg (weight_nonneg m j) (norm_nonneg (a j))
  have h0 (j : Mode) : 0 ≤ b j := (hp j).trans (h j)
  rw [← mul_pow, sq]
  exact mul_le_mul (h k) ((h k).trans (hb.le_tsum k (fun j _ => h0 j))) (hp k) (h0 k)

/-- The size of a classical solution supplies a single restart threshold. -/
theorem sob_upper {f : History} (hf : UniformRapid f S) (m : ℕ) :
    ∃ A : ℝ, ∀ t ∈ Icc 0 S, sob m (f t) ≤ A := by
  obtain ⟨b, hb, h⟩ := hf m
  exact ⟨_, fun t ht => (sob_summable (hf.atTime ht) m).tsum_le_tsum
    (square_majorant (m := m) hb (h t ht)) (hb.mul_right (∑' k, b k))⟩

/-- Dominated convergence in each squared Sobolev norm. -/
theorem sob_limit {A : ℕ → Field} {ℓ : Filter ℕ} (m : ℕ)
    {b : Mode → ℝ} (hb : Summable b) (h : ∀ n k, weight m k * ‖A n k‖ ≤ b k)
    (ht : ∀ k, Tendsto (fun n => A n k) ℓ (𝓝 (a k))) :
    Tendsto (fun n => sob m (A n)) ℓ (𝓝 (sob m a)) := by
  apply tendsto_tsum_of_dominated_convergence
    (f := fun n k => weight m k ^ 2 * ‖A n k‖ ^ 2)
    (g := fun k => weight m k ^ 2 * ‖a k‖ ^ 2)
    (hb.mul_right (∑' j, b j))
  · exact fun k => ((ht k).norm.pow 2).const_mul _
  · refine Eventually.of_forall ?_
    intro n k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact square_majorant hb (h n) k

theorem shorten {n : ℕ} {f : History} (hg : Galerkin β ν a n f S)
    {t : ℝ} (ht : t ∈ Ioc 0 S) : Galerkin β ν a n f t where
  pos := ht.1
  initial := hg.initial
  reality s hs := hg.reality s (Icc_subset_Icc_right ht.2 hs)
  support s hs := hg.support s (Icc_subset_Icc_right ht.2 hs)
  ode s hs k := (hg.ode s (Icc_subset_Icc_right ht.2 hs) k).mono (Icc_subset_Icc_right ht.2)

end GalerkinLimit

/-- One cofinal family of bounded boxes suffices. The norm threshold may
depend on the time horizon, the exponent, the coefficient and the datum. -/
theorem solves_of_galerkin_subsequence {β ν S : ℝ} {a : Field} {F : ℕ → History}
    (hg : ∀ n, Galerkin β ν a n (F n) S) (ha : Rapid a) (hn : 0 ≤ ν)
    {M : ℝ} (hM : ∃ᶠ n in atTop, ∀ t ∈ Icc 0 S, sob 3 (F n t) ≤ M) :
    ∃ f, Solves β ν a f S := by
  obtain ⟨N, hN, hc⟩ := extraction_of_frequently_atTop hM
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hg' : ∀ n, Galerkin β ν a (N n) (F (N n)) S := fun n => hg (N n)
  have h := GalerkinLimit.majorants (F := F ∘ N) hg' ha hn hc
  obtain ⟨f, hf, _⟩ := solves_of_galerkin_sizes (F := F ∘ N) hg' h u
    (hN.tendsto_atTop.mono_left hu)
  exact ⟨f, hf⟩

end DSQG
