/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Basin
public import Sqg.Rayleigh.Endpoint
import Mathlib.Tactic.FieldSimp

/-!
# Spectral-gap decay of large solutions in the bottom-shell basin

The ordinary bound controls the commutator. A second barrier, on the
exponentially weighted Sobolev energy, uses an enlarged comparison radius.
This gives the first-shell decay rate with a prefactor independent of N.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set

variable {β ν N A S c t : ℝ} {a : Field} {f : History}

theorem Solves.mass_spectral_decay (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ht : t ∈ Icc 0 S) :
    mass (f t) ≤ mass a * (Real.exp (-(ν*t)))^2 := by
  have h := (Rayleigh.zero_solves β ν hf.pos).l2_stability hf hb hu hn
    (M := 0) (fun _ _ => by simp) ht
  rw [sq, ← Real.exp_add, show -(ν*t) + -(ν*t) = 2 * (0 - ν) * t by ring]
  simpa only [sub_zero] using h

theorem Solves.excess_spectral_decay (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ht : t ∈ Icc 0 S) :
    excess (f t) ≤ excess a * (Real.exp (-(ν*t)))^2 := by
  have h := hf.weightedGap_antitone hb hu hn zero_le_one (left_mem_Icc.mpr hf.pos.le) ht ht.1
  simp only [weightedGap, Real.one_rpow, mul_one, one_mul, mul_zero, Real.exp_zero,
    hf.initial] at h
  rw [sq, ← Real.exp_add, show -(ν*t) + -(ν*t) = -(2 * ν * t) by ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

namespace Basin

private theorem scaled_data (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hi : InBasin β ν N A a)
    (hc : 1 ≤ c) (ht : t ∈ Icc 0 S) :
    mass (f t) ≤ (c^2*A*Real.exp (-(ν*t)))^2 ∧
    (c*N)^4 * excess (f t) ≤ (c^2*A*Real.exp (-(ν*t)))^2 := by
  obtain ⟨_, _, _, hm, he, _⟩ := hi
  constructor
  · have h := (hf.mass_spectral_decay hb hu hn ht).trans
      (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [mul_pow, mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (one_le_pow₀ hc))) (sq_nonneg _))
  · have h := mul_le_mul_of_nonneg_left (hf.excess_spectral_decay hb hu hn ht)
      (show 0 ≤ (c*N)^4 by positivity)
    have h' := mul_le_mul_of_nonneg_left he (show 0 ≤ c^4 * (Real.exp (-(ν*t)))^2 by positivity)
    linarith only [h, h']

private theorem strict_decay (ha : Datum a) (hb : 0 < β) (hn : 0 < ν)
    (hN : 1 ≤ N) (hc : 3 ≤ c^β) (hc' : 1 ≤ c)
    (hsmall : 2^24 * A ≤ ν * N^β)
    (hg : (∑' k, weight 1 k * ‖a k‖) ≤ 32896 * A)
    (hs : 0 < sob 5 a) (hl : (c*N)^β * sob 5 a ≤ 2 * sobLoss β 5 a) :
    ν * sob 5 a + (∑' k, weight 5 k ^ 2 * pair (a k) (adv a a k)) < ν * sobLoss β 5 a := by
  have he := (le_abs_self _).trans (sob_commutator_bound 5 ha.2 ha.1)
  rw [show 2 * Commutator.coeff 5 = 160 by norm_num [Commutator.coeff]] at he
  have hN' := Real.one_le_rpow hN hb.le
  have hν := le_mul_of_one_le_right hn.le hN'
  have h3 := mul_le_mul_of_nonneg_right hc (hn.le.trans hν)
  have hcoeff : 2 * (ν + 160 * ∑' k, weight 1 k * ‖a k‖) < ν * (c*N)^β := by
    rw [Real.mul_rpow (zero_le_one.trans hc') (zero_le_one.trans hN)]
    linarith only [hn, hg, hsmall, hν, h3]
  linarith only [he, mul_lt_mul_of_pos_right hcoeff hs, mul_le_mul_of_nonneg_left hl hn.le]

end Basin

theorem exponential_barrier {E : ℝ → ℝ} {B : ℝ} (hS : 0 < S)
    (hc : ContinuousOn E (Icc 0 S)) (h0 : E 0 < B^2)
    (hd : ∀ s ∈ Ioo 0 S, E s = (B*Real.exp (-(ν*s)))^2 →
      ∃ d, HasDerivAt E d s ∧ 2*ν*E s + d < 0) :
    E S ≤ (B*Real.exp (-(ν*S)))^2 := by
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -(ν*S) + -(ν*S) = -(2*ν*S) by ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply barrier (E := fun s => Real.exp (2*ν*s) * E s) hS
    ((continuousOn_const.mul continuousOn_id).rexp.mul hc)
  · simpa using h0
  intro s hs h
  have he : E s = (B*Real.exp (-(ν*s)))^2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -(ν*s) + -(ν*s) = -(2*ν*s) by ring, Real.exp_neg,
      ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne', mul_comm]
    exact h
  obtain ⟨d, hder, hneg⟩ := hd s hs he
  have hexp : HasDerivAt (fun r => Real.exp (2*ν*r)) (Real.exp (2*ν*s)*(2*ν)) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2*ν)).exp
  refine ⟨_, hexp.mul hder, ?_⟩
  linarith only [mul_lt_mul_of_pos_left hneg (Real.exp_pos (2*ν*s))]

theorem Solves.basin_sob_decay (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hi : InBasin β ν N A a)
    (hc : 1 ≤ c) (hβ : 3 ≤ c^β) :
    sob 5 (f S) ≤ (512 * (c*N)^3 * (c^2*A*Real.exp (-(ν*S))))^2 := by
  have hN := hi.1
  have hA := hi.2.1
  have hN' := zero_lt_one.trans_le hN
  have hc' := zero_lt_one.trans_le hc
  rw [← mul_assoc (512 * (c*N)^3)]
  apply exponential_barrier hf.pos (hf.sob_continuous hb hu 5)
  · rw [hf.initial]
    refine hi.2.2.2.2.2.trans_le (pow_le_pow_left₀ (by positivity) ?_ _)
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ 512*N^3*A) (one_le_pow₀ hc (n := 5))).trans_eq
      (by ring)
  intro t ht hs
  have hmem := Ioo_subset_Icc_self ht
  have hdata := hf.datum_at hmem
  rw [mul_assoc (512 * (c*N)^3)] at hs
  obtain ⟨hm, he⟩ := Basin.scaled_data hf hb hu hn hi hc hmem
  have hl := Basin.loss hdata.2 hb hu (one_le_mul_of_one_le_of_one_le hc hN) hm he hs
  have hm' := (hf.mass_le hb hu hn hmem).trans hi.2.2.2.1
  have he' := (mul_le_mul_of_nonneg_left (hf.excess_le hb hu hn hmem)
    (show 0 ≤ N^4 by positivity)).trans hi.2.2.2.2.1
  have hu' := (hf.shorten ht.1 ht.2.le).basin_bound hb hu hn hi
  have hg := Basin.gradient hdata.2 hN hA hm' he' hu'
  have hp : 0 < sob 5 (f t) := by rw [hs]; positivity
  have hd := Basin.strict_decay hdata hb hn hN hβ hc hi.2.2.1 hg hp hl
  refine ⟨_, hf.sob_rate_formula hb hu 5 ht, ?_⟩
  unfold sobLoss at hd
  linarith only [hd]

/-- A bound on the first absolute Fourier moment with the exact first-shell
exponential rate. The comparison parameter c can always be 3^(1/β). -/
theorem Solves.basin_gradient_decay (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hi : InBasin β ν N A a)
    (hc : 1 ≤ c) (hβ : 3 ≤ c^β) (ht : t ∈ Icc 0 S) :
    (∑' k, weight 1 k * ‖f t k‖) ≤ 32896 * (c^2*A*Real.exp (-(ν*t))) := by
  have hA := hi.2.1
  have hc' := zero_lt_one.trans_le hc
  have hN := zero_lt_one.trans_le hi.1
  obtain ⟨hm, he⟩ := Basin.scaled_data hf hb hu hn hi hc ht
  refine Basin.gradient (hf.datum_at ht).2 (one_le_mul_of_one_le_of_one_le hc hi.1)
    (by positivity) hm he ?_
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, hf.initial, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine hi.2.2.2.2.2.le.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ 512*N^3*A) (one_le_pow₀ hc (n := 5))).trans_eq
      (by ring)
  · exact (hf.shorten h ht.2).basin_sob_decay hb hu hn hi hc hβ

/-- Quantitative decay for the physical trajectory. The exponent is fixed
by the exact solutions supported on the first shell. -/
theorem Solves.basin_physical_decay (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hi : InBasin β ν N A a)
    (ht : t ∈ Icc 0 S) (x : Point) :
    let B := 32896 * ((3 ^ (1 / β))^2*A*Real.exp (-(ν*t)))
    |scalar (f t) x| ≤ B ∧ ‖flow (f t) x‖ ≤ B ∧
    ‖fderiv ℝ (scalar (f t)) x‖ ≤ 2*B ∧ ‖fderiv ℝ (flow (f t)) x‖ ≤ 2*B := by
  have hc := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by positivity : 0 ≤ 1 / β)
  have hβ : 3 ≤ ((3 : ℝ)^(1/β))^β := by
    rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  exact (hf.datum_at ht).physical_bounds (hf.basin_gradient_decay hb hu hn hi hc hβ ht) x

/-- One-sided stability around an exponentially decaying reference. -/
theorem Solves.decaying_stability {b : Field} {g : History} {G : ℝ}
    (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hG : ∀ s ∈ Icc 0 S, (∑' k, weight 1 k * ‖f s k‖) ≤ G * Real.exp (-(ν*s)))
    (ht : t ∈ Icc 0 S) :
    mass (g t - f t) ≤ mass (b - a) *
      Real.exp (2*G / ν * (1 - Real.exp (-(ν*t))) - 2 * ν * t) := by
  let P := fun s => 2*G/ν * (1 - Real.exp (-(ν*s))) - 2 * ν * s
  let Q := fun s => 2 * (G * Real.exp (-(ν*s)) - ν)
  have hd (s : ℝ) : HasDerivAt P (Q s) s := by
    have hd' := (((((hasDerivAt_id' s).const_mul ν).neg.exp).const_sub 1).const_mul
      (2*G/ν)).sub ((hasDerivAt_id' s).const_mul (2*ν))
    convert hd' using 1
    simp only [Q, Pi.neg_apply]
    field_simp
  have hM : ∀ s ∈ Ioo 0 S, 2 * ((∑' k, radius k * ‖f s k‖) - ν) ≤ Q s := by
    intro s hs
    have hmem := Ioo_subset_Icc_self hs
    have h := hG s hmem
    have hsum := (hf.rapid.atTime hmem).summable_weight 1
    have hcomp (k : Mode) : radius k * ‖f s k‖ ≤ weight 1 k * ‖f s k‖ :=
      mul_le_mul_of_nonneg_right (by simp [weight]) (norm_nonneg _)
    have h' := Summable.of_nonneg_of_le (fun k => mul_nonneg (radius_nonneg k)
      (norm_nonneg _)) hcomp hsum
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by norm_num)
    exact (h'.tsum_le_tsum hcomp hsum).trans h
  have hp : ContinuousOn P (Icc 0 S) := fun s _ => (hd s).continuousAt.continuousWithinAt
  have h := hf.l2_stability_of_majorant hg hb hu hn hp (fun s _ => hd s) hM ht
  rw [show P 0 = 0 by simp [P], sub_zero] at h
  exact h

/-- Stability relative to any reference trajectory in the basin. The
comparison solution may have arbitrary smooth data, on its lifespan. -/
theorem Solves.basin_stability {b : Field} {g : History}
    (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hi : InBasin β ν N A a)
    (hc : 1 ≤ c) (hβ : 3 ≤ c^β) (ht : t ∈ Icc 0 S) :
    mass (g t - f t) ≤ mass (b - a) *
      Real.exp (65792 * c^2 * A / ν * (1 - Real.exp (-(ν*t))) - 2 * ν * t) := by
  have hG : ∀ s ∈ Icc 0 S, (∑' k, weight 1 k * ‖f s k‖) ≤
      32896 * (c^2*A) * Real.exp (-(ν*s)) := by
    intro s hs
    rw [mul_assoc]
    exact hf.basin_gradient_decay hb hu hn hi hc hβ hs
  have h := hf.decaying_stability hg hb hu hn hG ht
  rwa [show 2 * (32896 * (c^2*A)) = 65792 * c^2 * A by ring] at h

end DSQG
