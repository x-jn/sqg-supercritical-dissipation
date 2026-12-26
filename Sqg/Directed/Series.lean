/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Charge
public import Sqg.Balances
public import Sqg.Moments

/-!
# Absolute convergence and allocation to the two larger modes
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

variable {a : Field} {β : ℝ}

lemma modeEnergy_nonneg (a : Field) (k : Mode) : 0 ≤ modeEnergy a k :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma W_bound (k : Mode) : |weight 3 k ^ 2| ≤ weight (3*2) k := by
  rw [abs_of_nonneg (sq_nonneg _), weight, weight, pow_mul]

lemma energy_sum (ha : Rapid a) : HasSum (modeEnergy a) (sob 3 a) :=
  (ha.energy_series W_bound).hasSum

lemma row_summable (ha : Rapid a) (q : Mode) :
    Summable (fun p => charge a p q) :=
  Summable.of_nonneg_of_le (fun p => charge_nonneg a p q)
    (fun p => charge_le a p q) (ha.summable_radius.mul_left (24:ℝ))

lemma highRow_summable (ha : Rapid a) (N : ℝ) (q : Mode) :
    Summable (fun p => if N < radius p then charge a p q else 0) := by
  apply Summable.of_nonneg_of_le _ _ (row_summable ha q)
  · intro p
    split
    · exact charge_nonneg _ _ _
    · exact le_rfl
  · intro p
    split
    · exact le_rfl
    · exact charge_nonneg _ _ _

private def exchange : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1, third v.1 v.2)
  invFun v := (v.1, third v.1 v.2)
  left_inv := by rintro ⟨p,q⟩; ext <;> simp [third]
  right_inv := by rintro ⟨p,q⟩; ext <;> simp [third]

private theorem single (ha : Rapid a) :
    HasSum (fun v : Mode × Mode => modeEnergy a v.2 * charge a v.1 v.2)
      (∑' q, modeEnergy a q * row a q) := by
  have hf := ha.summable_radius.mul_left (24:ℝ)
  have h : Summable (fun v : Mode × Mode => modeEnergy a v.1 * charge a v.2 v.1) := by
    apply Summable.of_nonneg_of_le _ _ ((energy_sum ha).summable.mul_of_nonneg hf
      (modeEnergy_nonneg a) (fun p => mul_nonneg (by norm_num)
        (mul_nonneg (radius_nonneg _) (norm_nonneg _))))
    · exact fun v => mul_nonneg (modeEnergy_nonneg _ _) (charge_nonneg _ _ _)
    · exact fun v => mul_le_mul_of_nonneg_left (charge_le a v.2 v.1) (modeEnergy_nonneg _ _)
  have he : (∑' v : Mode × Mode, modeEnergy a v.1 * charge a v.2 v.1) =
      ∑' q, modeEnergy a q * row a q := by
    rw [h.tsum_prod]
    apply tsum_congr
    intro q
    exact (row_summable ha q).tsum_mul_left (modeEnergy a q)
  exact (Equiv.prodComm Mode Mode).hasSum_iff.mpr (he ▸ h.hasSum :
    HasSum (fun v : Mode × Mode => modeEnergy a v.1 * charge a v.2 v.1)
      (∑' q, modeEnergy a q * row a q))

theorem charged_sum (ha : Rapid a) :
    HasSum (fun v : Mode × Mode =>
        (modeEnergy a v.2 + modeEnergy a (third v.1 v.2)) * charge a v.1 v.2)
      (2 * ∑' q, modeEnergy a q * row a q) := by
  rw [two_mul]
  have h := single ha
  apply (h.add (exchange.hasSum_iff.mpr h)).congr_fun
  rintro ⟨p,q⟩
  simp only [Function.comp_apply, exchange, Equiv.coe_fn_mk, charge_swap, add_mul]

theorem weighted_rows (ha : Rapid a) :
    Summable (fun q => modeEnergy a q * row a q) := by
  have h := (Equiv.prodComm Mode Mode).hasSum_iff.mpr (single ha)
  apply HasSum.summable (h.prod_fiberwise _)
  intro q
  exact (row_summable ha q).hasSum.mul_left _

theorem dissipative_budget (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (B ν : ℝ) :
    HasSum (fun q => modeEnergy a q * (B + ν * radius q ^ β))
      (B * sob 3 a + ν * sobLoss β 3 a) := by
  have h := (ha.loss_series hb hu W_bound).hasSum
  apply (((energy_sum ha).mul_left B).add (h.mul_left ν)).congr_fun
  intro q
  unfold modeEnergy
  ring

end DSQG.Directed
