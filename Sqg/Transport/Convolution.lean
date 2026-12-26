/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Series
public import Sqg.Synthesis.Fourier
public import Sqg.Differentiation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fourier multiplication and the time derivative of the synthesized scalar

The two products of synthesized fields converge absolutely on pairs of modes.
The bijection (k,p) ↦ (p,k−p) groups these pairs by their output frequency.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a b : Field} {β ν S t : ℝ} {f : History}

private def outputPair : Mode × Mode ≃ Mode × Mode where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨p,q⟩; simp

/-- An absolutely convergent product, still indexed by the input modes. -/
theorem hasSum_synth_mul (ha : Rapid a) (hb : Rapid b) (x : Point) :
    HasSum (fun z : Mode × Mode => (a z.1 * phase z.1 x) * (b z.2 * phase z.2 x))
      (synth a x * synth b x) := by
  refine (ha.hasSum_synth x).mul (hb.hasSum_synth x) ?_
  refine summable_mul_of_summable_norm (f := fun k => a k * phase k x)
    (g := fun k => b k * phase k x) ?_ ?_
  · simpa only [norm_mul, norm_phase, mul_one] using ha.summable_norm
  · simpa only [norm_mul, norm_phase, mul_one] using hb.summable_norm

/-- For real mean-zero inputs the coupled spectral convolution synthesizes
the negative transport term. This identity includes the output mode k = 0. -/
theorem hasSum_adv (ha : Datum a) (hb : Datum b) (x : Point) :
    HasSum (fun k => adv a b k * phase k x)
      (-(synth (velX a) x * synth (dx b) x + synth (velY a) x * synth (dy b) x)) := by
  have hx := hasSum_synth_mul ha.velX.2 hb.dx.2 x
  have hy := hasSum_synth_mul ha.velY.2 hb.dy.2 x
  have h := outputPair.hasSum_iff.mpr (hx.add hy).neg
  refine h.prod_fiberwise fun k => ?_
  refine (((ha.2.summable_interaction hb.2 k).hasSum).mul_right (phase k x)).congr_fun
    (fun p => ?_)
  change -((velX a p * phase p x) * (dx b (k-p) * phase (k-p) x) +
       (velY a p * phase p x) * (dy b (k-p) * phase (k-p) x)) =
      interaction a b k p * phase k x
  have hp : phase k x = phase p x * phase (k-p) x := by
    simpa only [add_sub_cancel] using phase_add p (k-p) x
  rw [interaction, transport_symbol, hp]
  ring

/-- Any nonnegative fractional power of the Fourier radius preserves rapid decay. -/
theorem Rapid.diss (ha : Rapid a) (hβ : 0 ≤ β) : Rapid (DSQG.diss β a) := by
  obtain ⟨n, hn⟩ := exists_nat_ge β
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => ?_) (ha (m + n))
  have hpow : radius k ^ β ≤ (1 + radius k) ^ n := by
    apply (Real.rpow_le_rpow (radius_nonneg _) (le_add_of_nonneg_left zero_le_one) hβ).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (radius_nonneg _)) hn
  rw [DSQG.diss, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) _), pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (weight_nonneg _ _)

theorem Datum.diss (ha : Datum a) (hβ : 0 ≤ β) : Datum (DSQG.diss β a) := by
  refine ⟨⟨by simp [DSQG.diss, ha.1.1], fun k => ?_⟩, ha.2.diss hβ⟩
  simp only [DSQG.diss, radius_neg, ha.1.2, Complex.star_def, map_mul, Complex.conj_ofReal]

theorem scalar_rhs (ha : Datum a) (hβ : 0 ≤ β) (ν : ℝ) (x : Point) :
    scalar (rhs β ν a) x =
      -(scalar (velX a) x * scalar (dx a) x + scalar (velY a) x * scalar (dy a) x) -
        ν * scalar (diss β a) x := by
  have hd := ((ha.2.diss hβ).hasSum_synth x).mul_left (ν : ℂ)
  have hz := (hasSum_adv ha ha x).sub hd
  have hz' : HasSum (fun k => rhs β ν a k * phase k x)
      (-(synth (velX a) x * synth (dx a) x + synth (velY a) x * synth (dy a) x)
        - (ν : ℂ) * synth (diss β a) x) := by
    refine hz.congr_fun (fun k => ?_)
    simp only [rhs, decayRate, diss, Complex.ofReal_mul]
    ring
  change (∑' k, rhs β ν a k * phase k x).re = _
  rw [hz'.tsum_eq, ha.velX.synth_eq, ha.velY.synth_eq, ha.dx.synth_eq, ha.dy.synth_eq,
    (ha.diss hβ).synth_eq]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_sub, Complex.ofReal_re]

/-- The termwise time equation passes to the entire scalar on [0,S].
The derivative series is absolutely summable uniformly on this interval. -/
theorem Solves.scalar_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun s => scalar (f s) x) (scalar (rhs β ν (f t)) x) (Icc 0 S) t := by
  obtain ⟨u, hsum, hbound⟩ := hf.rapid.rhs hb hu ν 0
  have h : HasDerivWithinAt (fun s => synth (f s) x) (synth (rhs β ν (f t)) x)
      (Icc 0 S) t := by
    refine hasDerivWithinAt_tsum_of_majorant (f := fun s k => f s k * phase k x)
      (g := fun s k => rhs β ν (f s) k * phase k x) (convex_Icc _ _) hsum
      (fun s hs => ((hf.rapid.atTime hs).hasSum_synth x).summable) ?_ ?_ ht
    · intro s hs k
      obtain ⟨z, hz, hd⟩ := hf.equation s hs k
      rw [rhs, adv, hz.tsum_eq]
      exact hd.mul_const (phase k x)
    · intro s hs k
      simpa only [norm_mul, norm_phase, mul_one, pow_zero, one_mul] using hbound s hs k
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h

end DSQG
