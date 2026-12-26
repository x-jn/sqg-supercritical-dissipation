/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Fourier
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smoothness of the synthesized scalar

The derivative series converges uniformly in the spatial argument by the
first absolute Fourier moment. After differentiating once, both coordinate
derivatives are again synthesized from rapidly decaying coefficients.
Induction therefore gives regularity of every finite order.
-/

@[expose] public section
noncomputable section
namespace DSQG
open scoped ContDiff

variable {a : Field}

private def frequency (k : Mode) : Point →L[ℝ] ℝ :=
  (k.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (k.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

private def modeDerivative (a : Field) (k : Mode) (x : Point) : Point →L[ℝ] ℂ :=
  a k • (phase k x • (Complex.I • (Complex.ofRealCLM.comp (frequency k))))

private theorem modeDerivative_apply (a : Field) (k : Mode) (x v : Point) :
    modeDerivative a k x v =
      dx a k * phase k x * (v.1 : ℂ) + dy a k * phase k x * (v.2 : ℂ) := by
  change a k * (phase k x * (Complex.I * (((k.1 : ℝ) * v.1 + (k.2 : ℝ) * v.2 : ℝ) : ℂ))) = _
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, dx, dy]
  ring

private theorem mode_deriv (a : Field) (k : Mode) (x : Point) :
    HasFDerivAt (fun y => a k * phase k y) (modeDerivative a k x) x :=
  (((Complex.ofRealCLM.hasFDerivAt.comp x (frequency k).hasFDerivAt).const_mul
    Complex.I).cexp).const_mul (a k)

private theorem modeDerivative_norm (a : Field) (k : Mode) (x : Point) :
    ‖modeDerivative a k x‖ ≤ ‖dx a k‖ + ‖dy a k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [modeDerivative_apply, add_mul]
  apply le_trans (norm_add_le _ _)
  simp only [norm_mul, norm_phase, mul_one, Complex.norm_real]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))

private theorem Rapid.synth_deriv (ha : Rapid a) (x : Point) :
    HasFDerivAt (synth a) (∑' k, modeDerivative a k x) x :=
  hasFDerivAt_tsum (f := fun k y => a k * phase k y)
    (ha.dx.summable_norm.add ha.dy.summable_norm) (mode_deriv a)
    (modeDerivative_norm a) (ha.hasSum_synth x).summable x

theorem Rapid.differentiable_synth (ha : Rapid a) : Differentiable ℝ (synth a) :=
  fun x => (ha.synth_deriv x).differentiableAt

theorem Rapid.fderiv_synth (ha : Rapid a) (x v : Point) :
    fderiv ℝ (synth a) x v =
      synth (DSQG.dx a) x * (v.1 : ℂ) + synth (DSQG.dy a) x * (v.2 : ℂ) := by
  rw [(ha.synth_deriv x).fderiv]
  have h : Summable (fun k => modeDerivative a k x) :=
    Summable.of_norm_bounded (ha.dx.summable_norm.add ha.dy.summable_norm)
      fun k => modeDerivative_norm a k x
  have hv : HasSum (fun k => modeDerivative a k x v) ((∑' k, modeDerivative a k x) v) :=
    h.hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ v)
  exact hv.unique ((((ha.dx.hasSum_synth x).mul_right (v.1 : ℂ)).add
    ((ha.dy.hasSum_synth x).mul_right (v.2 : ℂ))).congr_fun fun k => modeDerivative_apply a k x v)

theorem Rapid.differentiable_scalar (ha : Rapid a) : Differentiable ℝ (scalar a) :=
  fun x => (Complex.reCLM.hasFDerivAt.comp x (ha.synth_deriv x)).differentiableAt

theorem Rapid.fderiv_scalar (ha : Rapid a) (x v : Point) :
    fderiv ℝ (scalar a) x v =
      scalar (DSQG.dx a) x * v.1 + scalar (DSQG.dy a) x * v.2 := by
  have he : HasFDerivAt (scalar a) (Complex.reCLM.comp (fderiv ℝ (synth a) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (ha.differentiable_synth x).hasFDerivAt
  rw [he.fderiv, ContinuousLinearMap.comp_apply, ha.fderiv_synth]
  simp [scalar]

theorem Rapid.smooth (ha : Rapid a) : ContDiff ℝ ∞ (scalar a) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing a with
  | zero => simpa using ha.differentiable_scalar.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨ha.differentiable_scalar, fun h => ?_, fun v => ?_⟩
    · simp at h
    · simp_rw [ha.fderiv_scalar]
      exact ((ih ha.dx).mul contDiff_const).add ((ih ha.dy).mul contDiff_const)

/-- For the adopted sign of J the first component has a minus sign. -/
theorem Datum.flow_eq_rotated_grad (ha : Datum a) (x : Point) :
    flow a x =
      (-fderiv ℝ (scalar (DSQG.potential a)) x (0, 1), fderiv ℝ (scalar (DSQG.potential a)) x (1, 0)) := by
  rw [ha.potential.2.fderiv_scalar, ha.potential.2.fderiv_scalar]
  simp [flow, DSQG.velX, DSQG.velY, scalar, synth, neg_mul, tsum_neg]

theorem Datum.flow_smooth (ha : Datum a) : ContDiff ℝ ∞ (flow a) :=
  ha.velX.2.smooth.prodMk ha.velY.2.smooth

/-- The reconstructed vector field is divergence free on the periodic lift. -/
theorem Datum.flow_div_zero (ha : Datum a) (x : Point) :
    fderiv ℝ (fun y => (flow a y).1) x (1, 0) +
    fderiv ℝ (fun y => (flow a y).2) x (0, 1) = 0 := by
  change fderiv ℝ (scalar (DSQG.velX a)) x (1, 0) +
    fderiv ℝ (scalar (DSQG.velY a)) x (0, 1) = 0
  have e : DSQG.dx (DSQG.velX a) = -DSQG.dy (DSQG.velY a) := by
    funext k
    simp only [DSQG.velX, DSQG.velY, DSQG.dx, DSQG.dy, Pi.neg_apply]
    ring
  rw [ha.velX.2.fderiv_scalar, ha.velY.2.fderiv_scalar, e]
  simp [scalar, synth, neg_mul, tsum_neg]

end DSQG
