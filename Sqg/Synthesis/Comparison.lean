/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Relative
public import Sqg.Synthesis.Decay

/-!
# A time-dependent comparison with a smooth reference trajectory

An initial distance condition propagates on the entire common interval.
The comparison threshold for the fifth Sobolev moment decreases at exactly
the linear spectral-gap rate, so the resulting bound can be reused.
-/

@[expose] public section
noncomputable section
namespace DSQG.Relative
open Set

variable {β ν R L G H S t : ℝ} {a b : Field} {f g : History}

private theorem distance (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hG : 0 ≤ G) (hgrad : ∀ s ∈ Icc 0 S, (∑' k, weight 1 k * ‖f s k‖) ≤ G*Real.exp (-(ν*s)))
    (hd : R^4 * mass (b-a) * Real.exp (2*G/ν) ≤ L^2) (ht : t ∈ Icc 0 S) :
    R^4 * mass (g t - f t) ≤ (L*Real.exp (-(ν*t)))^2 := by
  have h := hf.decaying_stability hg hβ hu hn hgrad ht
  have h0 : 0 ≤ mass (b-a) := tsum_nonneg fun _ => mul_nonneg zero_le_one (sq_nonneg _)
  have he : 2*G/ν * (1 - Real.exp (-(ν*t))) - 2 * ν * t ≤
      2*G/ν + (-(ν*t) + -(ν*t)) := by
    linarith only [mul_nonneg (by positivity : 0 ≤ 2*G/ν) (Real.exp_pos (-(ν*t))).le]
  have hh := h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) h0)
  rw [Real.exp_add, Real.exp_add, ← sq] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ R^4)).trans ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

private theorem data_at (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hGL : G ≤ L) (hHL : H ≤ R^3*L)
    (hgrad : ∀ s ∈ Icc 0 S, (∑' k, weight 1 k * ‖f s k‖) ≤ G*Real.exp (-(ν*s)))
    (hsob : ∀ s ∈ Icc 0 S, sob 5 (f s) ≤ (H*Real.exp (-(ν*s)))^2)
    (hd : R^4 * mass (b-a) * Real.exp (2*G/ν) ≤ L^2) (ht : t ∈ Icc 0 S) :
    (∑' k, weight 1 k * ‖f t k‖) ≤ L*Real.exp (-(ν*t)) ∧
    sob 5 (f t) ≤ (R^3*(L*Real.exp (-(ν*t))))^2 ∧
    R^4 * mass (g t - f t) ≤ (L*Real.exp (-(ν*t)))^2 := by
  have he := (Real.exp_pos (-(ν*t))).le
  refine ⟨(hgrad t ht).trans (mul_le_mul_of_nonneg_right hGL he), ?_,
    distance hf hg hβ hu hn hG hgrad hd ht⟩
  rw [← mul_assoc]
  exact (hsob t ht).trans (pow_le_pow_left₀ (mul_nonneg hH he)
    (mul_le_mul_of_nonneg_right hHL he) 2)

theorem sob_bound (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hR : 1 ≤ R) (hL : 0 < L) (hsmall : 2^24 * L + 3*ν ≤ ν*R^β)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hGL : G ≤ L) (hHL : H ≤ R^3*L)
    (hgrad : ∀ s ∈ Icc 0 S, (∑' k, weight 1 k * ‖f s k‖) ≤ G*Real.exp (-(ν*s)))
    (hsob : ∀ s ∈ Icc 0 S, sob 5 (f s) ≤ (H*Real.exp (-(ν*s)))^2)
    (hd : R^4 * mass (b-a) * Real.exp (2*G/ν) ≤ L^2)
    (hs : sob 5 b < (256*R^3*L)^2) :
    sob 5 (g S) ≤ (256*R^3*L*Real.exp (-(ν*S)))^2 := by
  apply exponential_barrier hg.pos (hg.sob_continuous hβ hu 5) (by rwa [hg.initial])
  intro s hs' he
  have ht := Ioo_subset_Icc_self hs'
  obtain ⟨h1,h2,h3⟩ := data_at hf hg hβ hu hn hG hH hGL hHL hgrad hsob hd ht
  have hsmall' : 2^24 * (L*Real.exp (-(ν*s))) + 3*ν ≤ ν*R^β := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn.le ht.1))
    linarith only [hsmall, mul_le_of_le_one_right hL.le h]
  rw [mul_assoc (256*R^3)] at he
  have h := strict (hf.rapid.atTime ht) (hg.datum_at ht) hβ hu hn hR
    (by positivity : 0 < L*Real.exp (-(ν*s))) hsmall' h1 h2 h3 he
  refine ⟨_, hg.sob_rate_formula hβ hu 5 hs', ?_⟩
  unfold sobLoss at h
  linarith only [h]

theorem gradient_bound (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hR : 1 ≤ R) (hL : 0 < L) (hG : 0 ≤ G) (hH : 0 ≤ H) (hGL : G ≤ L) (hHL : H ≤ R^3*L)
    (hgrad : ∀ s ∈ Icc 0 S, (∑' k, weight 1 k * ‖f s k‖) ≤ G*Real.exp (-(ν*s)))
    (hsob : ∀ s ∈ Icc 0 S, sob 5 (f s) ≤ (H*Real.exp (-(ν*s)))^2)
    (hd : R^4 * mass (b-a) * Real.exp (2*G/ν) ≤ L^2) (ht : t ∈ Icc 0 S)
    (hs : sob 5 (g t) ≤ (256*R^3*L*Real.exp (-(ν*t)))^2) :
    (∑' k, weight 1 k * ‖g t k‖) ≤ 32897*L*Real.exp (-(ν*t)) := by
  obtain ⟨h1,h2,h3⟩ := data_at hf hg hβ hu hn hG hH hGL hHL hgrad hsob hd ht
  rw [mul_assoc (256*R^3)] at hs
  rw [mul_assoc]
  exact gradient (hf.rapid.atTime ht) (hg.rapid.atTime ht) hR
    (by positivity : 0 < L*Real.exp (-(ν*t))) h1 h2 h3 hs

end DSQG.Relative
