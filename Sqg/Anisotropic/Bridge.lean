/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE
public import Sqg.Basin
public import Sqg.Compact.Criterion

/-!
# Passing a small terminal norm from Fourier boxes to the full equation

A uniform order-three bound on a fixed interval gives a classical solution.
The order-five estimate only needs to hold at the final time, where convergence
of the Galerkin energies puts the exact solution in a global stability region.
-/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic
open Set Filter

private theorem in_basin {β ν : ℝ} {b : Field} (hn : 0 < ν) (hb : Rapid b)
    (hs : sob 5 b ≤ (ν / 2^30)^2) :
    InBasin β ν 1 (ν / 2^24) b := by
  have hmass : mass b ≤ sob 5 b := by
    simpa only [sob, weight, pow_zero, one_pow, mass] using
      GalerkinBounds.sob_mono hb (show (0 : ℕ) ≤ 5 by decide)
  have hham : 0 ≤ ham b := tsum_nonneg fun k =>
    mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _)
  have hm : mass b ≤ (ν / 2^24)^2 := (hmass.trans hs).trans
    (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) 2)
  refine ⟨le_rfl, by positivity, ?_, hm, ?_, ?_⟩
  · rw [Real.one_rpow, mul_one]
    exact le_of_eq (by ring)
  · rw [one_pow, one_mul, excess]
    exact (sub_le_self _ hham).trans hm
  · refine hs.trans_lt ?_
    rw [one_pow, mul_one]
    exact pow_lt_pow_left₀ (by linarith only [hn]) (by positivity) (by decide)

private theorem restart {β ν S : ℝ} {a : Field} {f : History} (hb : 0 < β)
    (hu : β ≤ 1) (hn : 0 < ν) (hf : Solves β ν a f S)
    (hs : sob 5 (f S) ≤ (ν / 2^30)^2) : ∃ g, Global β ν a g := by
  have hd := hf.datum_at (show S ∈ Icc 0 S from ⟨hf.pos.le, le_rfl⟩)
  obtain ⟨g, hg, _⟩ := global_of_basin hb hu hn hd (in_basin hn hd.2 hs)
  refine ⟨appendHistory f g S, fun T hT => ?_⟩
  have hsol := (hf.append (hg T hT).1).shorten hT (le_add_of_nonneg_left hf.pos.le)
  exact ⟨hsol, hsol.unique hb hu hn⟩

/-- The box sizes used to control the interval and to test smallness at
its endpoint can belong to disjoint unbounded subsets. The first test gives
full-sequence convergence of the endpoint norms, allowing the second one. -/
theorem bridge_cofinal {β ν S : ℝ} {a : Field} {F : ℕ → History}
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ha : Rapid a)
    (hg : ∀ n, Galerkin β ν a n (F n) S)
    (h₃ : ∃ M : ℝ, 0 < M ∧ ∃ᶠ n in atTop, ∀ t ∈ Icc 0 S, sob 3 (F n t) ≤ M^2)
    (h₅ : ∃ᶠ n in atTop, sob 5 (F n S) ≤ (ν / 2^30)^2) : ∃ f, Global β ν a f := by
  obtain ⟨M, _, hM⟩ := h₃
  obtain ⟨f, hf⟩ := solves_of_galerkin_subsequence hg ha hn.le hM
  have hlim := hf.galerkin_sob_tendsto hb hu hn hg 5
    (show S ∈ Icc 0 S from ⟨hf.pos.le, le_rfl⟩)
  apply restart hb hu hn hf
  by_contra! hbad
  obtain ⟨n, hlo, hhi⟩ := (h₅.and_eventually (hlim.eventually (lt_mem_nhds hbad))).exists
  exact hhi.not_ge hlo

/-- A single initial interval of uniform box control and a common small
terminal order-five norm suffice for global continuation. -/
theorem bridge {β ν S M : ℝ} {a : Field} (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (ha : Datum a) (hS : 0 < S) (hm : 0 < M)
    (h : ∀ (n : ℕ) (f : History), Galerkin β ν a n f S →
      (∀ t ∈ Icc 0 S, sob 3 (f t) ≤ M^2) ∧ sob 5 (f S) ≤ (ν / 2^30)^2) :
    ∃ f, Global β ν a f := by
  choose F hg using fun n => galerkin_exists hb hu hn ha n hS
  exact bridge_cofinal hb hu hn ha.2 hg
    ⟨M, hm, (Eventually.of_forall fun n => (h n _ (hg n)).1).frequently⟩
    (Eventually.of_forall fun n => (h n _ (hg n)).2).frequently

end DSQG.Anisotropic
