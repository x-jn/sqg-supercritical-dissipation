/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Bound

/-! # Signed transfer allocated to the two larger modes -/

@[expose] public section
noncomputable section
namespace DSQG.Directed

/-- The two larger modes receive a common signed rate. A vanishing
denominator forces the original transfer to vanish as well. -/
def signed (a : Field) (p q : Mode) : ℝ :=
  split a p q / (modeEnergy a q + modeEnergy a (third p q))

theorem signed_identity (a : Field) (p q : Mode) :
    (modeEnergy a q + modeEnergy a (third p q)) * signed a p q = split a p q := by
  unfold signed
  by_cases h : modeEnergy a q + modeEnergy a (third p q) = 0
  · have hq : modeEnergy a q = 0 :=
      le_antisymm ((le_add_of_nonneg_right (modeEnergy_nonneg _ _)).trans h.le)
        (modeEnergy_nonneg a q)
    have hw := pow_pos (zero_lt_one.trans_le (one_le_weight 3 q)) 2
    have ha : a q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hq).resolve_left hw.ne'))
    simp [h,split,block,phase,ha]
  · exact mul_div_cancel₀ _ h

theorem signed_swap (a : Field) (p q : Mode) : signed a p (third p q) = signed a p q := by
  have ht : third p (third p q) = q := by ext <;> simp [third]
  have hp : phase a p (third p q) = phase a p q := by
    rw [phase,phase,ht,mul_right_comm]
  have hw : wedge p (third p q) = -wedge p q := by
    simp [wedge,third]
    ring
  have hb : block a p (third p q) = block a p q := by
    rw [block,block,ht,hp,hw,determinant,determinant]
    ring
  have hf : first p (third p q) ↔ first p q := by
    rw [first,first,ht]
    exact and_congr_right (fun _ => and_comm)
  simp only [signed,split,hf,hb,ht,add_comm (modeEnergy a (third p q)) (modeEnergy a q)]

theorem signed_le (a : Field) (p q : Mode) : signed a p q ≤ charge a p q := by
  have h := add_nonneg (modeEnergy_nonneg a q) (modeEnergy_nonneg a (third p q))
  rcases h.eq_or_lt with hz | hp
  · rw [signed,← hz,div_zero]
    exact charge_nonneg a p q
  · exact (div_le_iff₀' hp).mpr (split_le a p q)

private theorem signed_neg (a : Field) (p q : Mode) : signed (-a) p q = -signed a p q := by
  have he (k : Mode) : modeEnergy (-a) k = modeEnergy a k := by simp [modeEnergy]
  have hp : phase (-a) p q = -phase a p q := by simp [phase]
  rw [signed,signed,he,he,split,split]
  split
  · rw [block,block,hp,mul_neg,mul_neg,neg_div]
  · simp

theorem signed_abs (a : Field) (p q : Mode) :
    |signed a p q| ≤ 24 * (radius p * ‖a p‖) := by
  have upper (b : Field) := (signed_le b p q).trans (charge_le b p q)
  refine abs_le.mpr ⟨?_,upper a⟩
  have h := upper (-a)
  rw [signed_neg,Pi.neg_apply,norm_neg] at h
  exact neg_le.mp h

end DSQG.Directed
