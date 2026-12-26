/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Signed

/-!
# Exact allocation of the signed work to the two larger modes

A product of summable majorants controls the absolute value on the
entire pair lattice. Interchanging the two larger modes then shows
that each ordered allocation has sum equal to the work.
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

def signedRow (a : Field) (q : Mode) : ℝ := ∑' p, signed a p q

def signedHigh (a : Field) (N : ℝ) (q : Mode) : ℝ :=
  ∑' p, if N < radius p then signed a p q else 0

theorem signedRow_summable {a : Field} (ha : Rapid a) (q : Mode) :
    Summable (fun p => signed a p q) := by
  apply Summable.of_norm_bounded (ha.summable_radius.mul_left (24:ℝ))
  intro p
  rw [Real.norm_eq_abs]
  exact signed_abs a p q

theorem signedHigh_summable {a : Field} (ha : Rapid a) (N : ℝ) (q : Mode) :
    Summable (fun p => if N < radius p then signed a p q else 0) := by
  apply Summable.of_norm_bounded (signedRow_summable ha q).abs
  intro p
  rw [Real.norm_eq_abs]
  split
  · exact le_rfl
  · exact abs_zero.le.trans (abs_nonneg _)

private def swap_large : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1, third v.1 v.2)
  invFun v := (v.1, third v.1 v.2)
  left_inv := by rintro ⟨p,q⟩; ext <;> simp [third]
  right_inv := by rintro ⟨p,q⟩; ext <;> simp [third]

private theorem signed_product {a : Field} (ha : Rapid a) :
    Summable (fun v : Mode × Mode => modeEnergy a v.2 * signed a v.1 v.2) := by
  have hs := (ha.summable_radius.mul_left (24:ℝ)).mul_of_nonneg (energy_sum ha).summable
    (fun p => mul_nonneg (by norm_num) (mul_nonneg (radius_nonneg p) (norm_nonneg _)))
    (modeEnergy_nonneg a)
  apply Summable.of_norm_bounded hs
  intro v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (modeEnergy_nonneg _ _), mul_comm (modeEnergy a v.2)]
  exact mul_le_mul_of_nonneg_right (signed_abs a v.1 v.2) (modeEnergy_nonneg _ _)

theorem work_signed {a : Field} (ha : Datum a) :
    HasSum (fun q => modeEnergy a q * signedRow a q) (work a) := by
  have hs := (signed_product ha.2).hasSum
  have hh : HasSum (fun v : Mode × Mode => split a v.1 v.2)
      (2 * ∑' v : Mode × Mode, modeEnergy a v.2 * signed a v.1 v.2) := by
    rw [two_mul]
    apply (hs.add (swap_large.hasSum_iff.mpr hs)).congr_fun
    rintro ⟨p,q⟩
    simp only [Function.comp_apply, swap_large, Equiv.coe_fn_mk, signed_swap, ← add_mul,
      signed_identity]
  have he : (∑' v : Mode × Mode, modeEnergy a v.2 * signed a v.1 v.2) = work a :=
    mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (hh.unique (work_split ha))
  rw [← he]
  apply ((Equiv.prodComm Mode Mode).hasSum_iff.mpr hs).prod_fiberwise
  intro q
  exact (signedRow_summable ha.2 q).hasSum.mul_left _

end DSQG.Directed
