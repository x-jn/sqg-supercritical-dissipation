/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideScales

/-!
# Polynomial smoothing on one clock interval

The polynomial degree can depend on the fixed dissipation power.
It is chosen once and does not depend on a cutoff or the datum.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Set

variable {A B β ν M K x : ℝ}

theorem polynomial_window {Y : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ)
    (hc : ContinuousOn Y (Icc 0 (1/A)))
    (hd : ∀ t ∈ Ioo 0 (1/A), (A*t)^(n+1) * Y t = B →
      ∃ d, HasDerivAt Y d t ∧ d ≤ (A - (n+3:ℝ)*A/(A*t)) * Y t) :
    Y (1/A) ≤ B := by
  let E (s : ℝ) := (A*s)^(n+1) * Y s
  have hx : ContinuousOn (fun s => A*s) (Icc 0 (1/A)) :=
    continuousOn_const.mul continuousOn_id
  have he : ContinuousOn E (Icc 0 (1/A)) := (hx.pow _).mul hc
  have hi : E 0 < B := by simpa only [E,mul_zero,zero_pow (Nat.succ_ne_zero _),zero_mul] using hB
  have h : E (1/A) ≤ B := by
    refine barrier (div_pos one_pos hA) he hi ?_
    intro t ht hcontact
    change (A*t)^(n+1) * Y t = B at hcontact
    obtain ⟨d,hder,hdle⟩ := hd t ht hcontact
    have hx0 := mul_pos hA ht.1
    have hx1 := (lt_div_iff₀' hA).mp ht.2
    have hy : 0 < Y t := pos_of_mul_pos_right
      (show 0 < (A*t)^(n+1)*Y t from hcontact.symm ▸ hB) (pow_pos hx0 (n+1)).le
    have hlin : HasDerivAt (fun s => A*s) A t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul A
    refine ⟨_,(hlin.pow (n+1)).mul hder,?_⟩
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((n+1:ℝ)*(A*t)^n*A) * Y t + (A*t)^(n+1) *
          ((A - (n+3:ℝ)*A/(A*t)) * Y t) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdle (pow_pos hx0 _).le) _
      _ = A * (A*t)^n * (A*t - 2) * Y t := by
        rw [pow_succ]
        field_simp [ht.1.ne']
        ring
      _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hA (pow_pos hx0 _))
        (by linarith only [hx1])) hy
  simpa only [E,mul_div_cancel₀ _ hA.ne',one_pow,one_mul] using h

def cutoff (n : ℕ) (β ν A : ℝ) := ((n+3:ℝ)*A/ν)^β⁻¹

theorem cutoff_pos (n : ℕ) (β : ℝ) (hn : 0 < ν) (hA : 0 < A) :
    0 < cutoff n β ν A := by unfold cutoff; positivity

theorem cutoff_pow (n : ℕ) (hb : 0 < β) (hn : 0 < ν) (hA : 0 < A) :
    (cutoff n β ν A)^β = (n+3:ℝ)*A/ν :=
  Real.rpow_inv_rpow (by positivity) hb.ne'

theorem cutoff_le (n : ℕ) (hb : 0 < β) (hn : 0 < ν) (hA : 0 < A) (hB : A ≤ B) :
    cutoff n β ν A ≤ cutoff n β ν B := by
  unfold cutoff
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by positivity)) hn.le) (inv_nonneg.mpr hb.le)

theorem cutoff_ge (n : ℕ) (hb : 0 < β) (hn : 0 < ν) (hA : 0 < A) (hM : 0 < M)
    (h : ν * M^β ≤ A) : M ≤ cutoff n β ν A := by
  apply (Real.rpow_le_rpow_iff hM.le (cutoff_pos n β hn hA).le hb).mp
  rw [cutoff_pow n hb hn hA,le_div_iff₀' hn]
  exact h.trans (le_mul_of_one_le_left hA.le (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))

theorem cutoff_decay (n : ℕ) (hb : 0 < β) (hn : 0 < ν) (hA : 0 < A)
    (hnβ : 1 ≤ (n+1:ℝ)*β) (hx : 0 < x) (hx' : x ≤ 1) :
    (n+3:ℝ)*A/x ≤ ν * (cutoff n β ν A / x^(n+1))^β := by
  have hp := cutoff_pos n β hn hA
  have hs : (x^(n+1))^β ≤ x := by
    rw [← Real.rpow_natCast_mul hx.le,Nat.cast_add,Nat.cast_one]
    exact (Real.rpow_le_rpow_of_exponent_ge hx hx' hnβ).trans_eq (Real.rpow_one _)
  rw [Real.div_rpow hp.le (by positivity),cutoff_pow n hb hn hA,← mul_div_assoc,
    mul_div_cancel₀ _ hn.ne']
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs

end DSQG.Cascade.Wide
