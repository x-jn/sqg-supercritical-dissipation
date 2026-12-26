/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Algebra
public import Sqg.Directed.Series
public import Sqg.Directed.Sym
public import Sqg.Directed.Low

/-!
# Dominating the rate of growth after dissipation
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

variable {a : Field} {β ν N M L : ℝ}

private lemma W_energy (a : Field) (q : Mode) :
    W (radius q) * ‖a q‖ ^ 2 = modeEnergy a q := by
  unfold modeEnergy W weight
  rw [← pow_mul]

lemma split_le (a : Field) (p q : Mode) :
    split a p q ≤ (modeEnergy a q + modeEnergy a (third p q)) * charge a p q := by
  have hp := mul_nonneg (add_nonneg (modeEnergy_nonneg a q)
    (modeEnergy_nonneg a (third p q))) (charge_nonneg a p q)
  rw [split]
  split
  · rename_i hf
    by_cases hb : a q = 0
    · simpa only [block, phase, hb, mul_zero, zero_mul, Complex.zero_re] using hp
    by_cases hc : a (third p q) = 0
    · simpa only [block, phase, hc, mul_zero, Complex.zero_re] using hp
    have h1 : radius (third p q) ≤ radius p + radius q := by
      rw [third,radius_neg]
      exact radius_add_le _ _
    have h2 : radius q ≤ radius p + radius (third p q) := by
      have h := radius_add_le (-p) (p+q)
      rw [neg_add_cancel_left, radius_neg] at h
      rw [third, radius_neg]
      exact h
    rw [← W_energy, ← W_energy]
    exact kernel_dominates hf.1 hf.2.1 hf.2.2 h1 h2
      (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hc)
  · exact hp

private lemma sum_le {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (h : HasSum f x) (k : HasSum g y) (hl : ∀ i, f i ≤ g i) : x ≤ y := by
  exact h.tsum_eq.symm.le.trans ((h.summable.tsum_le_tsum hl k.summable).trans k.tsum_eq.le)

theorem work_le (ha : Datum a) :
    work a ≤ ∑' q, modeEnergy a q * row a q := by
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  exact sum_le (work_split ha) (charged_sum ha.2) (fun v => split_le a v.1 v.2)

theorem highRow_zero (a : Field) (q : Mode) (h : radius q ≤ N) :
    highRow a N q = 0 := by
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  intro p
  split
  · rename_i hp
    exact le_antisymm (not_lt.mp fun hc =>
      (not_lt.mpr h) (hp.trans (charge_support hc).1.2.1)) (charge_nonneg _ _ _)
  · rfl

theorem row_budget (ha : Rapid a) (hm : mass a ≤ M) (N : ℝ) (q : Mode) :
    row a q ≤ lowBudget N M + highRow a N q :=
  low_budget ha hm N (fun p => charge a p q) (fun p => charge_nonneg a p q)
    (fun p => charge_le a p q)

theorem work_after_loss (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 ≤ ν) (hm : mass a ≤ M) (hL : 0 ≤ L)
    (hh : ∀ q, N < radius q → highRow a N q ≤ ν * radius q ^ β + L) :
    work a - ν * sobLoss β 3 a ≤ (lowBudget N M + L) * sob 3 a := by
  have hq (q : Mode) : row a q ≤ lowBudget N M + L + ν * radius q ^ β := by
    refine (row_budget ha.2 hm N q).trans ?_
    rw [add_assoc, add_comm L]
    apply add_le_add_right
    rcases lt_or_ge N (radius q) with h | h
    · exact hh q h
    · rw [highRow_zero a q h]
      exact add_nonneg (mul_nonneg hn (Real.rpow_nonneg (radius_nonneg _) _)) hL
  have hd := dissipative_budget ha.2 hb hu (lowBudget N M + L) ν
  apply sub_le_iff_le_add.mpr
  refine (work_le ha).trans ?_
  rw [← hd.tsum_eq]
  exact (weighted_rows ha.2).tsum_le_tsum
    (fun q => mul_le_mul_of_nonneg_left (hq q) (modeEnergy_nonneg a q)) hd.summable

end DSQG.Directed
