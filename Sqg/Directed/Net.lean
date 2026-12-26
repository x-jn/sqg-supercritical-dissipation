/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.SignedSeries
public import Sqg.Directed.Pulse
public import Sqg.Directed.Primitive

/-!
# Signed transfer after deleting an arbitrary disk

The same witness time works for a whole interval of admissible cutoffs.
Neither the frequency cutoff nor the maximizing mode is fixed in time.
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set

variable {a : Field} {f : History} {β ν T N M L : ℝ}

theorem signedHigh_le (ha : Rapid a) (N : ℝ) (q : Mode) :
    signedHigh a N q ≤ highRow a N q := by
  refine (signedHigh_summable ha N q).tsum_le_tsum (fun p => ?_)
    (highRow_summable ha N q)
  split
  · exact signed_le a p q
  · exact le_rfl

theorem signed_budget (ha : Rapid a) (hm : mass a ≤ M) (N : ℝ) (q : Mode) :
    signedRow a q ≤ lowBudget N M + signedHigh a N q := by
  let d (p : Mode) := signed a p q - if N < radius p then signed a p q else 0
  have hd : Summable d := (signedRow_summable ha q).sub (signedHigh_summable ha N q)
  have h1 : Summable (fun p => |d p|) := hd.abs
  have h2 (p : Mode) : |d p| ≤ 24 * (radius p * ‖a p‖) := by
    dsimp only [d]
    split
    · rw [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (radius_nonneg _) (norm_nonneg _))
    · rw [sub_zero]
      exact signed_abs _ _ _
  have h0 (p : Mode) : (if N < radius p then |d p| else 0) = 0 := by
    by_cases h : N < radius p <;> simp [d,h]
  have h := low_budget ha hm N (fun p => |d p|) (fun _ => abs_nonneg _) h2
  rw [tsum_congr h0,tsum_zero,add_zero] at h
  have he : (∑' p, d p) ≤ lowBudget N M :=
    (hd.tsum_le_tsum (fun p => le_abs_self _) h1).trans h
  apply sub_le_iff_le_add.mp
  rw [signedRow,signedHigh,← (signedRow_summable ha q).tsum_sub (signedHigh_summable ha N q)]
  exact he

theorem net_bound (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 ≤ ν)
    (hm : mass a ≤ M) (hL : 0 ≤ L)
    (hh : ∀ q, N < radius q → signedHigh a N q ≤ ν * radius q ^ β + L) :
    production β ν a ≤ (lowBudget N M + L) * sob 3 a := by
  have hq (q : Mode) : signedRow a q ≤ lowBudget N M + L + ν * radius q ^ β := by
    refine (signed_budget ha.2 hm N q).trans ?_
    rw [add_assoc,add_comm L]
    apply add_le_add_right
    rcases lt_or_ge N (radius q) with h | h
    · exact hh q h
    · refine (signedHigh_le ha.2 N q).trans ?_
      rw [highRow_zero a q h]
      exact add_nonneg (mul_nonneg hn (Real.rpow_nonneg (radius_nonneg _) _)) hL
  have hs := work_signed ha
  have hd := dissipative_budget ha.2 hb hu (lowBudget N M + L) ν
  apply sub_le_iff_le_add.mpr
  exact hs.tsum_eq.symm.le.trans ((hs.summable.tsum_le_tsum
    (fun q => mul_le_mul_of_nonneg_left (hq q) (modeEnergy_nonneg a q))
    hd.summable).trans hd.tsum_eq.le)

/-- Every proposed lower cutoff satisfying the stated mass budget works
at the same time. The tested excess and the cutoff can both grow. -/
def Simultaneous (β ν T M : ℝ) (f : History) : Prop :=
  ∀ s c B : ℝ, s < T → c < 1 →
    ∃ t ∈ Ioo (max 0 s) T, ∀ N L : ℝ, 0 ≤ L →
      lowBudget N M + L ≤ B + c / (T-t) →
        ∃ q : Mode, N < radius q ∧
          Summable (fun p => if N < radius p then signed (f t) p q else 0) ∧
          ν * radius q ^ β + L < signedHigh (f t) N q

theorem simultaneous (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    Simultaneous β ν T (mass a) f := by
  intro s c B hs hc
  obtain ⟨t,ht,hd,hm,h⟩ := pulse hf hb hu hn s c B hs hc
  refine ⟨t, ht, ?_⟩
  intro N L hL hB
  have h0 : 0 ≤ sob 3 (f t) := (sq_nonneg _).trans
    (lower_at hf hn t ⟨(max_lt_iff.mp ht.1).1,ht.2⟩).le
  by_contra! hbad
  exact (not_le.mpr h) ((net_bound hd hb hu hn.le hm hL (N := N)
    (fun q hq => hbad q hq (signedHigh_summable hd.2 N q))).trans
      (mul_le_mul_of_nonneg_right hB h0))

theorem physical_simultaneous {φ : Point → ℝ} {θ : PhysicalPath}
    (hf : ClassicalFiniteMaximal β ν φ θ T) (ha : SmoothDatum φ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    Simultaneous β ν T (mass (coeff φ)) (fun t => coeff (θ t)) :=
  simultaneous (hf.toSpectral ha hb hu) hb hu hn


/-- A bound valid on a terminal interval must pay at least a logarithm.
An arbitrary time-dependent cutoff may be selected separately at each time. -/
theorem accumulated (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {s B : ℝ} (hs : s < T) {H G : ℝ → ℝ}
    (hH : ∀ t ∈ Ioo (max 0 s) T, HasDerivAt H (G t) t)
    (hh : ∀ t ∈ Ioo (max 0 s) T, ∃ N L : ℝ, 0 ≤ L ∧
      lowBudget N (mass a) + L ≤ B + G t ∧
      ∀ q, N < radius q → signedHigh (f t) N q ≤ ν * radius q ^ β + L) :
    ∃ C u : ℝ, u ∈ Ioo (max 0 s) T ∧ ∀ t ∈ Ioo u T, C ≤ H t + Real.log (T-t) := by
  apply primitive_lower (B := B) hf.1 hs (rate_at hf hb hu) (lower_at hf hn) hH
  intro t ht
  have hi : t ∈ Ioo 0 T := ⟨(max_lt_iff.mp ht.1).1,ht.2⟩
  obtain ⟨hd,hm⟩ := state_at hf hb hu hn hi
  obtain ⟨N,L,hL,hB,hq⟩ := hh t ht
  exact (net_bound hd hb hu hn.le hm hL hq).trans (mul_le_mul_of_nonneg_right hB
    ((sq_nonneg _).trans (lower_at hf hn t hi).le))

theorem forward_witness (ha : Rapid a) {q : Mode} (hs : 0 < signedHigh a N q) :
    ∃ p : Mode, N < radius p ∧ first p q ∧
      0 < (radius (third p q) - radius q) * (wedge p q * phase a p q) := by
  by_contra! h
  have hz := hs.trans_le (signedHigh_le ha N q)
  apply (not_le.mpr hz)
  apply tsum_nonpos
  intro p
  split
  · rename_i hp
    apply not_lt.mp
    intro hc
    obtain ⟨hf,hb⟩ := charge_support hc
    exact (not_le.mpr hb) (h p hp hf)
  · exact le_rfl

end DSQG.Directed
