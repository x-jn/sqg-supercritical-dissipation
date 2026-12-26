/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Physical

/-!
# Periodic Fourier synthesis

A rapidly decaying sequence gives an absolutely convergent trigonometric
series. Integer frequencies imply periodicity, while conjugate symmetry
makes the real part equal to the original series. The spatial derivative
and velocity multipliers preserve the class of data.
-/

@[expose] public section
noncomputable section
namespace DSQG

variable {a : Field}

theorem norm_phase (k : Mode) (x : Point) : ‖phase k x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_add (p q : Mode) (x : Point) :
    phase (p + q) x = phase p x * phase q x := by
  unfold phase
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 3
  ring

theorem phase_neg (k : Mode) (x : Point) : phase (-k) x = star (phase k x) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul,
    ← neg_add, Complex.ofReal_neg, mul_neg]

theorem phase_periodic (p : Mode) (x : Point) (k : Mode) :
    phase p (x + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) = phase p x := by
  let n : ℤ := p.1 * k.1 + p.2 * k.2
  unfold phase
  rw [← mul_one (Complex.exp (Complex.I * (((p.1 : ℝ) * x.1 + (p.2 : ℝ) * x.2 : ℝ) : ℂ))),
      ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 1
  simp only [n, Prod.fst_add, Prod.snd_add, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Int.cast_add, Int.cast_mul]
  ring

theorem Rapid.hasSum_synth (ha : Rapid a) (x : Point) :
    HasSum (fun k => a k * phase k x) (synth a x) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded ha.summable_norm fun k => by
    rw [norm_mul, norm_phase, mul_one]

theorem Rapid.hasSum_scalar (ha : Rapid a) (x : Point) :
    HasSum (fun k => (a k * phase k x).re) (scalar a x) :=
  Complex.hasSum_re (ha.hasSum_synth x)

theorem Datum.synth_eq (ha : Datum a) (x : Point) : synth a x = ((scalar a x : ℝ) : ℂ) := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  have hs := ha.2.hasSum_synth x
  apply hs.star.unique
  refine ((Equiv.neg Mode).hasSum_iff.mpr hs).congr_fun fun k => ?_
  change star (a k * phase k x) = a (-k) * phase (-k) x
  rw [ha.1.2, phase_neg, Complex.star_def, map_mul]

theorem Rapid.periodic (ha : Rapid a) (x : Point) (k : Mode) :
    scalar a (x + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) = scalar a x := by
  apply (ha.hasSum_scalar _).unique
  exact (ha.hasSum_scalar x).congr_fun fun p => by rw [phase_periodic]

private theorem rapid_of_deriv_bound (ha : Rapid a) (b : Field)
    (h : ∀ k, ‖b k‖ ≤ (1 + radius k) * ‖a k‖) : Rapid b := by
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => ?_) (ha (m + 1))
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k) (weight_nonneg m k)

theorem Rapid.dx (ha : Rapid a) : Rapid (DSQG.dx a) := by
  refine rapid_of_deriv_bound ha _ fun k => ?_
  rw [DSQG.dx, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right
    ((abs_fst_le_radius k).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)

theorem Rapid.dy (ha : Rapid a) : Rapid (DSQG.dy a) := by
  refine rapid_of_deriv_bound ha _ fun k => ?_
  rw [DSQG.dy, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right
    ((abs_snd_le_radius k).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)

theorem Rapid.potential (ha : Rapid a) : Rapid (DSQG.potential a) := by
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left ?_ (weight_nonneg m k)) (ha m)
  rw [DSQG.potential, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg k)]
  by_cases hk : k = 0
  · simp [hk]
  exact div_le_self (norm_nonneg _) (one_le_radius hk)

theorem Datum.dx (ha : Datum a) : Datum (DSQG.dx a) := by
  refine ⟨⟨by simp [DSQG.dx], fun k => ?_⟩, ha.2.dx⟩
  simp only [DSQG.dx, Prod.fst_neg, Int.cast_neg, ha.1.2 k, Complex.star_def, map_mul,
    Complex.conj_I, map_intCast, neg_mul, mul_neg]

theorem Datum.dy (ha : Datum a) : Datum (DSQG.dy a) := by
  refine ⟨⟨by simp [DSQG.dy], fun k => ?_⟩, ha.2.dy⟩
  simp only [DSQG.dy, Prod.snd_neg, Int.cast_neg, ha.1.2 k, Complex.star_def, map_mul,
    Complex.conj_I, map_intCast, neg_mul, mul_neg]

theorem Datum.potential (ha : Datum a) : Datum (DSQG.potential a) := by
  refine ⟨⟨by simp [DSQG.potential], fun k => ?_⟩, ha.2.potential⟩
  simp only [DSQG.potential, radius_neg, ha.1.2 k, Complex.star_def, map_div₀, Complex.conj_ofReal]

theorem Datum.velX (ha : Datum a) : Datum (DSQG.velX a) := by
  have h := ha.potential.dy
  refine ⟨⟨by simp [DSQG.velX, h.1.1], fun k => ?_⟩, fun m => ?_⟩
  · simp only [DSQG.velX, Pi.neg_apply, h.1.2 k, star_neg]
  simpa only [DSQG.velX, Pi.neg_apply, norm_neg] using h.2 m

theorem Datum.velY (ha : Datum a) : Datum (DSQG.velY a) := ha.potential.dx

end DSQG
