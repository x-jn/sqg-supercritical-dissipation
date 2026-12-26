/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Axis
public import Sqg.Transport.Maximum
public import Sqg.Synthesis.Joint
public import Sqg.Balances
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiated classical SQG equation

Each differentiated time equation is obtained by differentiating the
absolutely convergent Fourier series. The transport term is expanded
in physical space after differentiation in a coordinate direction.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a : Field} {f : History} {β ν S t : ℝ} {i : Bool}

/-- The i-th column of the spatial derivative of the velocity. -/
def flowColumn (a : Field) (i : Bool) (x : Point) : Point :=
  (scalar (partialField i (velX a)) x, scalar (partialField i (velY a)) x)

/-- Action of a vector on the two scalar partial derivatives. -/
def directionalValue (a : Field) (x v : Point) : ℝ :=
  v.1 * scalar (dx a) x + v.2 * scalar (dy a) x

theorem Rapid.directionalValue (ha : Rapid a) (x v : Point) :
    DSQG.directionalValue a x v = fderiv ℝ (scalar a) x v := by
  rw [ha.fderiv_scalar, DSQG.directionalValue]
  ring

theorem Datum.flowColumn (ha : Datum a) (i : Bool) (x : Point) :
    DSQG.flowColumn a i x = fderiv ℝ (flow a) x (axisDir i) := by
  have hd := (ha.velX.2.differentiable_scalar x).hasFDerivAt.prodMk
    (ha.velY.2.differentiable_scalar x).hasFDerivAt
  unfold flow
  rw [hd.fderiv]
  exact Prod.ext (ha.velX.2.partial_dir i x).symm (ha.velY.2.partial_dir i x).symm

private theorem SmoothLift.Generated.partial {g : History} (hg : SmoothLift.Generated f g) (i : Bool) :
    SmoothLift.Generated f (fun t => partialField i (g t)) := by
  cases i
  · exact hg.dx
  · exact hg.dy

theorem Solves.partial_continuous (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (i : Bool) :
    ContinuousOn (fun z : ℝ × Point => scalar (partialField i (f z.1)) z.2)
      (Icc 0 S ×ˢ (univ : Set Point)) :=
  (((SmoothLift.Generated.base (f := f)).partial i).smooth_real hf hb hu).continuousOn

theorem Solves.partial_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Icc 0 S) (i : Bool) (x : Point) :
    HasDerivWithinAt (fun s => scalar (partialField i (f s)) x)
      (scalar (partialField i (rhs β ν (f t))) x) (Icc 0 S) t := by
  have h := (SmoothLift.Generated.base (f := fun s => rhs β ν (f s))).partial i
  obtain ⟨u,hsum,hbound⟩ := h.rapid (hf.rapid.rhs hb hu ν) 0
  have hd : HasDerivWithinAt (fun s => synth (partialField i (f s)) x)
      (synth (partialField i (rhs β ν (f t))) x) (Icc 0 S) t := by
    refine hasDerivWithinAt_tsum_of_majorant
      (f := fun s k => partialField i (f s) k * phase k x)
      (g := fun s k => partialField i (rhs β ν (f s)) k * phase k x)
      (convex_Icc _ _) hsum
      (fun s hs => (((hf.rapid.atTime hs).partialField i).hasSum_synth x).summable) ?_ ?_ ht
    · intro s hs k
      cases i
      · exact ((hf.mode_deriv s hs k).const_mul (Complex.I * (k.1 : ℂ))).mul_const _
      · exact ((hf.mode_deriv s hs k).const_mul (Complex.I * (k.2 : ℂ))).mul_const _
    · intro s hs k
      simpa only [norm_mul, norm_phase, mul_one, pow_zero, one_mul] using hbound s hs k
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd

private theorem Rapid.line_zero (ha : Rapid a) (i : Bool) (x : Point) :
    HasDerivAt (fun r => scalar a (axisShift i x r)) (scalar (DSQG.partialField i a) x) 0 := by
  simpa only [axisShift, zero_smul, add_zero] using ha.axis_line i x 0

theorem partial_rhs (ha : Datum a) (hβ : 0 ≤ β) (hr : Rapid (rhs β ν a)) (i : Bool) (x : Point) :
    scalar (partialField i (rhs β ν a)) x =
      -(fderiv ℝ (scalar (partialField i a)) x (flow a x)) -
        directionalValue a x (flowColumn a i x) - ν * scalar (diss β (partialField i a)) x := by
  have hdx := (ha.velX.2.line_zero i x).fun_mul (ha.dx.2.line_zero i x)
  have hdy := (ha.velY.2.line_zero i x).fun_mul (ha.dy.2.line_zero i x)
  have hd := (hdx.fun_add hdy).neg.fun_sub (((ha.2.diss hβ).line_zero i x).const_mul ν)
  have hL := hr.line_zero i x
  simp_rw [scalar_rhs ha hβ] at hL
  have he := hL.unique hd
  have hx : partialField i (dx a) = dx (partialField i a) := partial_commute i false a
  have hy : partialField i (dy a) = dy (partialField i a) := partial_commute i true a
  rw [he, hx, hy, partial_diss, (ha.2.partialField i).fderiv_scalar]
  simp only [flow, flowColumn, directionalValue, axisShift, zero_smul, add_zero]
  ring

/-- Differentiated physical equation, with the velocity column separated
from advection of the partial derivative. -/
theorem Solves.partial_transport (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Icc 0 S) (i : Bool) (x : Point) :
    HasDerivWithinAt (fun s => scalar (partialField i (f s)) x)
      (-(fderiv ℝ (scalar (partialField i (f t))) x (flow (f t) x)) -
        directionalValue (f t) x (flowColumn (f t) i x) -
        ν * scalar (diss β (partialField i (f t))) x) (Icc 0 S) t := by
  have hd := hf.partial_deriv hb hu ht i x
  rw [partial_rhs (hf.datum_at ht) hb.le ((hf.rapid.rhs hb hu ν).atTime ht)] at hd
  exact hd

end DSQG
