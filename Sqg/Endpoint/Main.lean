/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Regular

/-! # A critical initial data class and a uniform critical tail test -/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint
open Set Filter Topology

variable {β ν S T L B : ℝ} {a : Field} {f : History}

theorem endpoint_estimate (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hi : Admissible β ν B L a) :
    sob 5 (f S) ≤ upper L a := by
  have hl : 65536 * drift 0 a ≤ ν * L^β := by simpa [drift,scale] using hi.2.2.2.1
  apply tail_bound hf hb hu hn hi.1 hi.2.2.1 hi.2.1 hl
  intro t ht j _
  exact propagate (hf.shorten ht.1 ht.2.le) hb hu hn hi j

/-- Initial critical control with no upper bound on any higher Sobolev norm.
The second conclusion bounds all times uniformly for each fixed datum. -/
theorem global_of_critical (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Datum a) (hi : Admissible β ν B L a) :
    ∃ f, Global β ν a f ∧ ∀ t, 0 ≤ t →
      Envelope β B (f t) ∧ sob 5 (f t) ≤ upper L a := by
  have hbound : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ S : ℝ, 0 < S → S < T →
      ∀ f : History, Solves β ν a f S → sob 5 (f S) ≤ M :=
    fun _ _ => ⟨_, fun _ _ _ _ hf => endpoint_estimate hf hb hu hn hi⟩
  obtain ⟨f, hf⟩ := global_of_sob_bound (uniform_local hb hu hn)
    (fun h => h.unique hb hu hn) ha hbound
  refine ⟨f, hf, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [(hf 1 one_pos).1.initial]
    refine ⟨fun j => (hi.2.2.2.2.2 j).le, sob_of_caps ha ?_⟩
    intro j
    exact ((Y_le_sob ha.2 _).trans_lt
      (lt_add_of_pos_of_le zero_lt_one (le_max_left _ _))).le
  · exact ⟨propagate (hf t ht).1 hb hu hn hi, endpoint_estimate (hf t ht).1 hb hu hn hi⟩

/-- A bounded set of low frequencies has a finite reference length. -/
theorem choose_scale (hb : 0 < β) (hn : 0 < ν) (a : Field) (i : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ 65536 * drift i a ≤ ν * L^β := by
  let v := |65536 * drift i a / ν| + 1
  have hp : 0 ≤ v := by unfold v; positivity
  refine ⟨max 1 (v ^ β⁻¹), le_max_left _ _, ?_⟩
  rw [mul_comm ν, ← div_le_iff₀ hn]
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hp β⁻¹)
    (le_max_right (1:ℝ) (v ^ β⁻¹)) hb.le
  rw [Real.rpow_inv_rpow hp hb.ne'] at he
  exact (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans he)

/-- At every candidate finite singularity and after every positive restart
time, critical smallness fails arbitrarily high up the dyadic ladder. -/
theorem necessary_tail (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hB : 0 < B)
    (hs : 65536 * (factor β * B) ≤ ν) (i : ℕ) :
    ∃ t ∈ Ioo 0 T, ∃ j > i, level β B (scale j) < Y (scale j) (f t) := by
  obtain ⟨L, hL, hA⟩ := choose_scale hb hn a i
  have hv := (hf.blowup hb hu hn).eventually (eventually_gt_atTop (upper L a))
  have hlate : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo 0 T := Ioo_mem_nhdsLT hf.1
  obtain ⟨S, hS, hv'⟩ := (hlate.and hv).exists
  by_contra! h
  exact hv'.not_ge (tail_bound (hf.2.1 S hS.1 hS.2) hb hu hn hB hs hL hA
    (fun t ht j hj => h t ⟨ht.1,ht.2.trans hS.2⟩ j hj))

theorem late_tail (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hB : 0 < B)
    (hs : 65536 * (factor β * B) ≤ ν) (i : ℕ) {s : ℝ} (ht : s ∈ Ioo 0 T) :
    ∃ t ∈ Ioo s T, ∃ j > i, level β B (scale j) < Y (scale j) (f t) := by
  obtain ⟨t,ht',j,hj,h⟩ := necessary_tail (hf.restart ht) hb hu hn hB hs i
  exact ⟨t+s, ⟨lt_add_of_pos_left s ht'.1, (lt_sub_iff_add_lt.mp ht'.2)⟩, j,hj,h⟩

end DSQG.Endpoint
