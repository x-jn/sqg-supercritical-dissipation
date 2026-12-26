/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact.Inflation
public import Sqg.Compact.Finite
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The exact unforced problem as a family of finite arithmetic tests

Each witness consists of two natural numbers, one rational time parameter
and a finite array of rational pairs. The forward Euler error estimate is
used in both directions. No trajectory appears in the finite predicate.
For the fixed power 3/4 and coefficient one the tests use field operations,
order comparisons, finite sums, natural powers, and square roots.

No claim is made about successful certificates for arbitrarily high
thresholds from one fixed initial cap.
-/

@[expose] public section
noncomputable section
open Set

namespace DSQG
namespace FiniteTest
open GalerkinODE

/-- One rational time parameter and a rational pair per box frequency. -/
abbrev Samples (n : ℕ) := ℚ × (↥(box n) → ℚ × ℚ)

def pack (z : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm ((z.1 : ℝ), (z.2 : ℝ))

def decode {n : ℕ} (w : Samples n) : ℝ × Space n :=
  ((w.1 : ℝ), fun i => pack (w.2 i))

theorem dense_decode (n : ℕ) : DenseRange (decode (n := n)) := by
  have hq : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hc : DenseRange pack := Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (hq.prodMap hq) Complex.equivRealProdCLM.symm.continuous
  exact hq.prodMap (DenseRange.piMap (f := fun _ : ↥(box n) => pack) (fun _ => hc))

def time (r : ℝ) : ℝ := max 0 (min r 1)

theorem time_mem (r : ℝ) : time r ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem time_id {r : ℝ} (hr : r ∈ Icc 0 1) : time r = r :=
  by rw [time, min_eq_left hr.2, max_eq_right hr.1]

/-- Error cap computed before the experiment. -/
def error (β ν M : ℝ) (n N : ℕ) : ℝ :=
  defect (slope β ν (M+2) n) (M+2) (1 / (N : ℝ)) N

/-- A finite list of strict tests on a rational array. -/
def Accepts (β ν M j : ℝ) (n N : ℕ) (w : Samples n) : Prop :=
  0 < N ∧ error β ν M n N < 1 ∧ value (decode w).2 < M ∧
    j + gain (M+2) n * error β ν M n N <
      score β ν N (time (decode w).1) (decode w).2

variable {β ν M j : ℝ} {n N : ℕ}

private theorem rationalize {t : ℝ} (ht : t ∈ Icc 0 1) {x : Space n}
    (hN : 0 < N) (he : error β ν M n N < 1) (hm : value x < M)
    (hgt : j + gain (M+2) n * error β ν M n N < score β ν N t x) :
    ∃ w, Accepts β ν M j n N w := by
  let U := {p : ℝ × Space n | value p.2 < M ∧
    j + gain (M+2) n * error β ν M n N < score β ν N (time p.1) p.2}
  have hcont : Continuous time := continuous_const.max (continuous_id.min continuous_const)
  have hopen : IsOpen U :=
    (isOpen_lt ((continuous_value n).comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_score β ν n N).comp
        ((hcont.comp continuous_fst).prodMk continuous_snd)))
  have hu : (t,x) ∈ U := ⟨hm, by simpa only [time_id ht] using hgt⟩
  obtain ⟨w, hw⟩ := (dense_decode n).exists_mem_open hopen ⟨_, hu⟩
  exact ⟨w, hN, he, hw⟩

/-- Each accepted experiment produces an exact projected trajectory, and
each pair of strict inequalities on one such trajectory has an accepted
finite rational certificate at the same cutoff. -/
theorem accepts_iff (hn : 0 ≤ ν) :
    (∃ N w, Accepts β ν M j n N w) ↔
      ∃ g : History, Galerkin β ν (g 0) n g 1 ∧ sob 3 (g 0) < M ∧
        ∃ t ∈ Icc 0 1, j < sob 3 (g t) := by
  constructor
  · rintro ⟨N, w, hN, he, hm, hgt⟩
    let x := (decode w).2
    let t := time (decode w).1
    obtain ⟨g, hg⟩ := galerkin_exists_nonneg (β := β) hn (field_real x) n one_pos
    have h0 : g 0 = field x := hg.initial.trans (field_support x)
    have h := score_bound hg hn hm.le (time_mem (decode w).1) hN he.le
    refine ⟨g, ?_, ?_, t, time_mem _, ?_⟩
    · rw [h0]; exact hg
    · rw [h0, ← value_eq]; exact hm
    · have h' := (abs_le.mp h).1
      change j + gain (M+2) n * error β ν M n N < score β ν N t x at hgt
      change -(gain (M+2) n * error β ν M n N) ≤ sob 3 (g t) - score β ν N t x at h'
      linarith only [h', hgt]
  · rintro ⟨g, hg, hm, t, ht, hgt⟩
    let x := restrict n (g 0)
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hx : field x = g 0 := (field_restrict n (hg.reality 0 hz)).trans (hg.support 0 hz)
    have hxg : Galerkin β ν (field x) n g 1 := by rw [hx]; exact hg
    have hxm : value x < M := by rw [value_eq, hx]; exact hm
    let C := gain (M+2) n
    let L := slope β ν (M+2) n
    have hr : 0 ≤ M+2 := add_nonneg ((GalerkinBounds.sob_nonneg _ _).trans hm.le) (by norm_num)
    have hc : 0 ≤ C := gain_nonneg hr _
    have hl : 0 ≤ L := slope_nonneg _ _ hr _
    have hε : 0 < min 1 ((sob 3 (g t) - j) / (2*C+1)) :=
      lt_min one_pos (div_pos (sub_pos.mpr hgt) (by positivity))
    obtain ⟨N, hN, he⟩ := defect_small hl hr hε
    obtain ⟨he1, he2⟩ := lt_min_iff.mp he
    have he' := (lt_div_iff₀ (show 0 < 2*C+1 by positivity)).mp he2
    have hh := (abs_le.mp (score_bound hxg hn hxm.le ht hN he1.le)).2
    refine ⟨N, rationalize ht hN he1 hxm ?_⟩
    change j + C * defect L (M+2) (1/N) N < score β ν N t x
    change sob 3 (g t) - score β ν N t x ≤ C * defect L (M+2) (1/N) N at hh
    linarith only [hh, he', defect_nonneg hl hr (by positivity : 0 ≤ 1/(N : ℝ)) N]

/-- All fractional powers at the fixed target are iterated square roots. -/
theorem target_radius (k : Mode) :
    radius k ^ target = Real.sqrt (Real.sqrt (radius k ^ (3 : ℕ))) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (radius_nonneg k), ← Real.rpow_mul (radius_nonneg k)]
  norm_num [target]

end FiniteTest
open FiniteTest

/-- Arithmetic tests of unbounded growth on a single bounded initial set. -/
def CertifiedGrowth (β ν : ℝ) : Prop :=
  ∃ M : ℕ, ∀ j : ℕ, ∃ n N : ℕ, ∃ w : Samples n, Accepts β ν M j n N w

theorem certifiedGrowth_iff_boxGrowth {β ν : ℝ} (hn : 0 ≤ ν) :
    CertifiedGrowth β ν ↔ BoxGrowth β ν 1 := by
  constructor
  · rintro ⟨M, h⟩
    refine ⟨M, fun j => ?_⟩
    obtain ⟨n, h⟩ := h j
    obtain ⟨g, hg, hm, hlarge⟩ := (accepts_iff hn).mp h
    exact ⟨n, g, hg, hm.le, hlarge⟩
  · rintro ⟨M, h⟩
    refine ⟨M+1, fun j => ?_⟩
    obtain ⟨n, g, hg, hm, hlarge⟩ := h j
    refine ⟨n, (accepts_iff hn).mpr ⟨g, hg, hm.trans_lt ?_, hlarge⟩⟩
    exact_mod_cast Nat.lt_succ_self M

theorem goalA_iff_certifiedGrowth {β ν : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    GoalA β ν ↔ CertifiedGrowth β ν := by
  rw [certifiedGrowth_iff_boxGrowth hn.le, goalA_iff_boxGrowth hb hu hn one_pos]

theorem problemA_iff_certifiedGrowth : ProblemA ↔ CertifiedGrowth target 1 := by
  rw [certifiedGrowth_iff_boxGrowth zero_le_one, problemA_iff_boxGrowth]

theorem problemB_iff_no_certificates :
    ProblemB ↔ ∀ M : ℕ, ∃ j : ℕ, ∀ n N : ℕ, ∀ w : Samples n, ¬ Accepts target 1 M j n N w := by
  have h : ¬ CertifiedGrowth target 1 ↔ ProblemB := by
    rw [← problemA_iff_certifiedGrowth, target_dichotomy, not_not]
  rw [← h]
  simp only [CertifiedGrowth, not_exists, not_forall]

end DSQG
