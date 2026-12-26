/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Defs
public import Sqg.Barrier
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive real power of the elapsed time as an integrating factor -/
@[expose] public section
noncomputable section
namespace DSQG.Power.Window
open Set

/-- Only interior contacts require a derivative, so the power may have
a singular derivative at zero. The endpoint estimate is independent of
the initial value. -/
theorem bound {Y : ℝ → ℝ} {A K p : ℝ} (hA : 0 < A) (hK : 0 < K) (hp : 0 < p)
    (hc : ContinuousOn Y (Icc 0 (1/A)))
    (hd : ∀ t ∈ Ioo 0 (1/A), (A*t)^p * Y t = K →
      ∃ d, HasDerivAt Y d t ∧ d ≤ (A - (4 + 4*p) * A / (A*t)) * Y t) :
    Y (1/A) ≤ K := by
  let E := fun s => (A*s)^p * Y s
  have hx : ContinuousOn (fun s => A*s) (Icc 0 (1/A)) :=
    continuousOn_const.mul continuousOn_id
  have he : ContinuousOn E (Icc 0 (1/A)) :=
    (hx.rpow_const (p := p) (fun _ _ => Or.inr hp.le)).mul hc
  have hi : E 0 < K := by simpa only [E,mul_zero,Real.zero_rpow hp.ne',zero_mul] using hK
  have h : E (1/A) ≤ K := by
    refine barrier (div_pos one_pos hA) he hi ?_
    intro t ht hcontact
    change (A*t)^p * Y t = K at hcontact
    have hx0 := mul_pos hA ht.1
    have hx1 : A*t < 1 := (lt_div_iff₀' hA).mp ht.2
    have hxp := Real.rpow_pos_of_pos hx0 p
    have hy := pos_of_mul_pos_right (hK.trans_eq hcontact.symm) hxp.le
    obtain ⟨d,hder,hdle⟩ := hd t ht hcontact
    have hlin : HasDerivAt (fun s => A*s) A t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul A
    have hpow := hlin.rpow_const (p := p) (Or.inl hx0.ne')
    refine ⟨_,hpow.mul hder,?_⟩
    calc
      _ ≤ A * p * (A*t)^(p-1) * Y t +
          (A*t)^p * ((A - (4 + 4*p) * A / (A*t)) * Y t) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdle hxp.le) _
      _ = A / (A*t) * (A*t)^p * Y t * (A*t - 4 - 3*p) := by
        rw [Real.rpow_sub_one hx0.ne']
        field_simp [ht.1.ne']
        ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos (mul_pos (div_pos hA hx0) hxp) hy)
        (by linarith only [hx1,hp])
  simpa only [E,mul_div_cancel₀ _ hA.ne',Real.one_rpow,one_mul] using h

variable {β ν M N x : ℝ}

theorem omega_positive (β : ℝ) (hM : 0 < M) (hN : 0 < N) :
    0 < omega β N M := by unfold omega; positivity

theorem comparison_positive (hb : 0 < β) (hM : 0 < M) (hN : 0 < N) :
    0 < comparison β N M := by
  have ho := omega_positive β hM hN
  unfold comparison
  positivity

theorem allowance_positive (hb : 0 < β) (hn : 0 < ν) (hN : 0 < N) :
    0 < allowance β ν N := by
  have hd : 0 < gap β := half_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb))
  unfold allowance level size stepRadius
  positivity

theorem comparison_lower (hb : 0 < β) (hM : 0 < M) (hm : M ≤ N) :
    M ≤ comparison β N M := by
  have hp := Real.rpow_pos_of_pos hM β
  have h₁ : M^β ≤ omega β N M := by
    calc
      _ = Real.sqrt (M^β * M^β) := (Real.sqrt_mul_self hp.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hM.le hm hb.le) hp.le
  have h₂ : 1 ≤ 4 + 4/β := by linarith only [show 0 < 4/β by positivity]
  have h₃ := h₁.trans (le_mul_of_one_le_left (hp.le.trans h₁) h₂)
  have h₄ := Real.rpow_le_rpow hp.le h₃ (inv_pos.mpr hb).le
  rwa [Real.rpow_rpow_inv hM.le hb.ne'] at h₄

theorem comparison_cost (hb : 0 < β) (hM : 0 < M) (hN : 0 < N)
    (hx : 0 < x) :
    (comparison β N M / x^β⁻¹)^β = (4 + 4*β⁻¹) * omega β N M / x := by
  have hr := comparison_positive hb hM hN
  have ho := omega_positive β hM hN
  rw [Real.div_rpow hr.le (by positivity), Real.rpow_inv_rpow hx.le hb.ne',
    comparison, Real.rpow_inv_rpow (by positivity) hb.ne', div_eq_mul_inv (4:ℝ) β]

end DSQG.Power.Window
