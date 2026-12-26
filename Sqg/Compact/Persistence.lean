/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Growth
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Propagating a bound through fixed time steps

When a sequence has been controlled up to time t, compactness and uniqueness
can give a stronger bound on all sufficiently late indices at t. Combined
with a common short-time differential inequality this propagates control to
the end of the interval. The finitely many exceptional indices can vary with t.
-/

@[expose] public section
noncomputable section
open Set Filter

namespace DSQG.GalerkinLimit

private theorem finite_bound {S : ℝ} {E : ℕ → ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (E n) (Icc 0 S)) (m : ℕ) :
    ∃ A : ℝ, ∀ n < m, ∀ t ∈ Icc 0 S, E n t ≤ A := by
  induction m with
  | zero => exact ⟨0, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn (hc m)).bddAbove
    refine ⟨max A B, ?_⟩
    intro n hn t ht
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
    · exact (hA n h t ht).trans (le_max_left _ _)
    · exact (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)

private theorem shifted_short_time {S K N s t : ℝ} {e : ℝ → ℝ}
    (hK : 0 < K) (hN : 0 < N)
    (he : ∀ r ∈ Icc 0 S, 0 ≤ e r)
    (hd : ∀ r ∈ Icc 0 S, ∃ d, HasDerivWithinAt e d (Icc 0 S) r ∧
      d ≤ K * Real.sqrt (e r) * e r)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (hst : s ≤ t)
    (hstep : t - s ≤ (4 * K * N)⁻¹) (h0 : e s ≤ N^2) : e t ≤ 3 * N^2 := by
  have hmap : MapsTo (fun r => s + r) (Icc 0 (t - s)) (Icc 0 S) := by
    intro r hr
    exact ⟨add_nonneg hs.1 hr.1, by dsimp; linarith only [hr.2, ht.2]⟩
  have hd' : ∀ r ∈ Icc 0 (t-s), ∃ d,
      HasDerivWithinAt (fun x => e (s+x)) d (Icc 0 (t-s)) r ∧
        d ≤ K * Real.sqrt (e (s+r)) * e (s+r) := by
    intro r hr
    obtain ⟨d, hd₁, hd₂⟩ := hd _ (hmap hr)
    refine ⟨d, ?_, hd₂⟩
    have ha : HasDerivWithinAt (fun x => s + x) 1 (Icc 0 (t-s)) r :=
      (hasDerivWithinAt_id r _).const_add s
    simpa only [Function.comp_def, mul_one] using hd₁.comp r ha hmap
  have h := GalerkinBounds.short_time (E := fun x => e (s+x)) hK hN hstep
    (fun _ hr => he _ (hmap hr)) (by simpa using h0) hd'
    (show t - s ∈ Icc 0 (t-s) from ⟨sub_nonneg.mpr hst, le_rfl⟩)
  simpa using h

/-- Uniform boundedness follows if every controlled prefix gives a uniform
eventual bound at its right endpoint. No growth rate is assumed for the
number of exceptional indices. -/
theorem persist {S K N : ℝ} {E : ℕ → ℝ → ℝ}
    (hK : 0 < K) (hN : 0 < N)
    (he : ∀ n r, r ∈ Icc 0 S → 0 ≤ E n r)
    (hd : ∀ n r, r ∈ Icc 0 S → ∃ d, HasDerivWithinAt (E n) d (Icc 0 S) r ∧
      d ≤ K * Real.sqrt (E n r) * E n r)
    (h0 : ∀ n, E n 0 ≤ N^2)
    (hl : ∀ t ∈ Ioc 0 S, (∃ A : ℝ, ∀ n r, r ∈ Icc 0 t → E n r ≤ A) →
      ∀ᶠ n in atTop, E n t ≤ N^2) :
    ∃ M : ℝ, ∀ n t, t ∈ Icc 0 S → E n t ≤ M := by
  let δ := (4 * K * N)⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  have hc : ∀ n, ContinuousOn (E n) (Icc 0 S) :=
    fun n r hr => (hd n r hr).choose_spec.1.continuousWithinAt
  have hind : ∀ j : ℕ, ∃ M : ℝ, ∀ n t, t ∈ Icc 0 S → t ≤ j * δ → E n t ≤ M := by
    intro j
    induction j with
    | zero =>
      refine ⟨N^2, ?_⟩
      intro n t ht hj
      rw [le_antisymm (by simpa using hj : t ≤ 0) ht.1]
      exact h0 n
    | succ j ih =>
      obtain ⟨A, hA⟩ := ih
      by_cases hdone : S ≤ j * δ
      · exact ⟨A, fun n t ht _ => hA n t ht (ht.2.trans hdone)⟩
      have hr : (j : ℝ) * δ ∈ Icc 0 S := ⟨by positivity, (lt_of_not_ge hdone).le⟩
      have hend : ∀ᶠ n in atTop, E n (j * δ) ≤ N^2 := by
        rcases hr.1.eq_or_lt with h | h
        · rw [← h]
          exact Eventually.of_forall h0
        · exact hl _ ⟨h, hr.2⟩ ⟨A, fun n t ht => hA n t ⟨ht.1, ht.2.trans hr.2⟩ ht.2⟩
      obtain ⟨m, hm⟩ := eventually_atTop.mp hend
      obtain ⟨B, hB⟩ := finite_bound hc m
      refine ⟨max A (max B (3*N^2)), ?_⟩
      intro n t ht hstep
      rcases le_total t (j * δ) with h | h
      · exact (hA n t ht h).trans (le_max_left _ _)
      apply le_trans _ (le_max_right _ _)
      rcases lt_or_ge n m with hnm | hnm
      · exact (hB n hnm t ht).trans (le_max_left _ _)
      apply le_trans _ (le_max_right _ _)
      refine shifted_short_time hK hN (he n) (hd n) hr ht h ?_ (hm n hnm)
      change t - j * δ ≤ δ
      rw [Nat.cast_succ, add_mul, one_mul] at hstep
      linarith only [hstep]
  obtain ⟨j, hj⟩ := exists_nat_gt (S / δ)
  obtain ⟨M, hM⟩ := hind j
  exact ⟨M, fun n t ht => hM n t ht (ht.2.trans ((div_lt_iff₀ hp).mp hj).le)⟩

end DSQG.GalerkinLimit
