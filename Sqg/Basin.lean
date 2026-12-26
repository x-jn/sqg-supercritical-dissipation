/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.LowCost
public import Sqg.Interpolation
public import Sqg.Local
public import Sqg.Barrier

/-!
# Global smoothness on a scale-dependent neighbourhood of the bottom shell

The free length parameter is the reciprocal of N. The first shell has no
amplitude cap since only the excess is charged the N⁴ penalty. No frequency
cutoff is made in the actual solution.
-/

@[expose] public section
noncomputable section

namespace DSQG
open Set

/-- A sufficient condition involving the initial datum alone. -/
def InBasin (β ν N A : ℝ) (a : Field) : Prop :=
  1 ≤ N ∧ 0 < A ∧ 2^24 * A ≤ ν * N ^ β ∧
    mass a ≤ A^2 ∧ N^4 * excess a ≤ A^2 ∧ sob 5 a < (512 * N^3 * A)^2

namespace Basin

variable {β ν A N S : ℝ} {a : Field} {f : History}

theorem gradient (ha : Rapid a) (hN : 1 ≤ N) (hA : 0 < A)
    (hm : mass a ≤ A^2) (he : N^4 * excess a ≤ A^2) (hs : sob 5 a ≤ (512 * N^3 * A)^2) :
    (∑' k, weight 1 k * ‖a k‖) ≤ 32896 * A := by
  have hN0 := zero_lt_one.trans_le hN
  have hm' := Real.sqrt_le_iff.mpr ⟨hA.le, hm⟩
  have he' : N^2 * Real.sqrt (excess a) ≤ A := by
    refine le_of_sq_le_sq ?_ hA.le
    rw [mul_pow, Real.sq_sqrt (excess_nonneg ha), ← pow_mul]
    exact he
  have hs' : Real.sqrt (sob 5 a) / N^3 ≤ 512 * A := by
    rw [div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, hs.trans_eq (by ring)⟩
  exact (gradient_interpolation_explicit ha hN).trans (by linarith only [hm',he',hs'])

theorem loss (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    (hm : mass a ≤ A^2) (he : N^4 * excess a ≤ A^2) (hs : sob 5 a = (512 * N^3 * A)^2) :
    N^β * sob 5 a ≤ 2 * sobLoss β 5 a := by
  have hN0 := zero_lt_one.trans_le hN
  have hm' : mass a ≤ N^6 * A^2 := hm.trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hN))
  have he' : N^10 * excess a ≤ N^6 * A^2 := by
    simpa only [← mul_assoc, ← pow_add] using
      mul_le_mul_of_nonneg_left he (pow_nonneg hN0.le 6)
  have hlo : 2 * (65536 * (mass a + N^10 * excess a)) ≤ sob 5 a := by
    rw [hs]
    linarith only [hm', he']
  linarith only [sob_loss_lower ha hb hu hN,
    mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hN0.le β)]

theorem strict (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hN : 1 ≤ N) (hA : 0 < A) (hsmall : 2^24 * A ≤ ν * N^β)
    (hm : mass a ≤ A^2) (he : N^4 * excess a ≤ A^2) (hs : sob 5 a = (512 * N^3 * A)^2) :
    (∑' k, weight 5 k ^ 2 * pair (a k) (adv a a k)) < ν * sobLoss β 5 a := by
  have hN0 := zero_lt_one.trans_le hN
  have hsp : 0 < sob 5 a := by rw [hs]; positivity
  have hc := (le_abs_self _).trans (sob_commutator_bound 5 ha.2 ha.1)
  have hcoeff : 2 * Commutator.coeff 5 = 160 := by norm_num [Commutator.coeff]
  rw [hcoeff] at hc
  have hg := gradient ha.2 hN hA hm he hs.le
  have hlt : 2 * (160 * ∑' k, weight 1 k * ‖a k‖) < ν * N^β := by
    linarith only [hg, hA, hsmall]
  have hdiff := mul_le_mul_of_nonneg_left (loss ha.2 hb hu hN hm he hs) hn.le
  linarith only [hc, mul_lt_mul_of_pos_right hlt hsp, hdiff]

end Basin

variable {β ν A N S : ℝ} {a : Field} {f : History}

theorem Solves.basin_bound (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hi : InBasin β ν N A a) :
    sob 5 (f S) ≤ (512 * N^3 * A)^2 := by
  obtain ⟨hN, hA, hsmall, hm, he, hs⟩ := hi
  apply barrier hf.pos (hf.sob_continuous hb hu 5) (by rwa [hf.initial])
  intro t ht ht'
  have htc := Ioo_subset_Icc_self ht
  have hm' := (hf.mass_le hb hu hn htc).trans hm
  have he' := (mul_le_mul_of_nonneg_left (hf.excess_le hb hu hn htc)
    (show 0 ≤ N^4 from by positivity)).trans he
  have hlt := Basin.strict (hf.datum_at htc) hb hu hn hN hA hsmall hm' he' ht'
  exact ⟨_, hf.sob_rate_formula hb hu 5 ht,
    mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt)⟩

/-- Global smoothness with no upper bound on the bottom-shell amplitude.
The smaller the excess, the larger the admissible frequency scale. -/
theorem global_of_basin (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Datum a) (hi : InBasin β ν N A a) :
    ∃ f, Global β ν a f ∧ ∀ t, 0 ≤ t → sob 5 (f t) ≤ (512 * N^3 * A)^2 := by
  have hbound : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ S : ℝ, 0 < S → S < T →
      ∀ f : History, Solves β ν a f S → sob 5 (f S) ≤ M :=
    fun _ _ => ⟨_, fun _ _ _ _ hf => hf.basin_bound hb hu hn hi⟩
  obtain ⟨f, hf⟩ := global_of_sob_bound (uniform_local hb hu hn)
    (fun h => h.unique hb hu hn) ha hbound
  refine ⟨f, hf, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [(hf 1 one_pos).1.initial]
    exact hi.2.2.2.2.2.le
  · exact (hf t ht).1.basin_bound hb hu hn hi

theorem global_three_quarters_of_basin (hn : 0 < ν)
    (ha : Datum a) (hi : InBasin (3/4) ν N A a) :
    ∃ f, Global (3/4) ν a f ∧ ∀ t, 0 ≤ t → sob 5 (f t) ≤ (512 * N^3 * A)^2 :=
  global_of_basin (by norm_num) (by norm_num) hn ha hi

end DSQG
