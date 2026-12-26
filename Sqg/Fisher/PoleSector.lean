/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example

/-!
# The harmonic sector for the explicit pole

Removing the affine term gives a factor 1/P - 1. Both radial and angular
derivatives of this factor are taken before using the trigonometric identity
that cancels their contributions to the polar equation.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

open Filter Set Topology Real

private def A (p : ℝ) := 1 / p - 1
private def B (p q : ℝ) := -q / p^2
private def C (p q r : ℝ) := 2 * q^2 / p^3 - r / p^2

private theorem ruleA {p : RFun} {x q : ℝ} (h : HasDerivAt p q x) (hp : p x ≠ 0) :
    HasDerivAt (fun y => A (p y)) (B (p x) q) x := by
  refine (((hasDerivAt_const x (1:ℝ)).fun_div h hp).sub_const 1).congr_deriv ?_
  simp [B]

private theorem ruleB {p q : RFun} {x r : ℝ} (h : HasDerivAt p (q x) x)
    (k : HasDerivAt q r x) (hp : p x ≠ 0) :
    HasDerivAt (fun y => B (p y) (q y)) (C (p x) (q x) r) x := by
  refine (k.neg.fun_div (h.fun_pow 2) (pow_ne_zero 2 hp)).congr_deriv ?_
  unfold C
  norm_num
  field_simp
  ring

private def Pa (φ t : ℝ) := 2 * exp t * cos φ
private def Paa (φ t : ℝ) := -2 * exp t * sin φ
private def Pt (φ t : ℝ) := 2 * exp t * (sin φ + exp t)
private def Ptt (φ t : ℝ) := 2 * exp t * (sin φ + 2 * exp t)

private theorem angleP (φ t : ℝ) :
    HasDerivAt (fun θ => P θ t) (Pa φ t) φ := by
  refine ((((Real.hasDerivAt_sin φ).const_mul (2 * exp t)).const_add 1).add_const
    (exp t ^ 2)).congr_deriv ?_
  rfl

private theorem anglePa (φ t : ℝ) :
    HasDerivAt (fun θ => Pa θ t) (Paa φ t) φ := by
  refine ((Real.hasDerivAt_cos φ).const_mul (2 * exp t)).congr_deriv ?_
  unfold Paa
  ring

private theorem radiusP (φ t : ℝ) : HasDerivAt (P φ) (Pt φ t) t := by
  have h := Real.hasDerivAt_exp t
  refine ((((h.const_mul 2).mul_const (sin φ)).const_add 1).add
    (h.fun_pow 2)).congr_deriv ?_
  unfold Pt
  norm_num
  ring

private theorem radiusPt (φ t : ℝ) : HasDerivAt (Pt φ) (Ptt φ t) t := by
  have h := Real.hasDerivAt_exp t
  refine ((h.const_mul 2).fun_mul (h.const_add (sin φ))).congr_deriv ?_
  unfold Ptt
  ring

private theorem width (t : ℝ) :
    HasDerivAt (fun y => exp (-y / 2)) (-exp (-t/2) / 2) t := by
  refine ((hasDerivAt_id' t).neg.div_const 2).exp.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

private theorem angleW {φ t : ℝ} (hp : P φ t ≠ 0) :
    HasDerivAt (fun θ => W θ t) (exp (-t/2) *
      (-sin φ * A (P φ t) + cos φ * B (P φ t) (Pa φ t))) φ := by
  refine (((Real.hasDerivAt_cos φ).const_mul (exp (-t/2))).fun_mul
    (ruleA (angleP φ t) hp)).congr_deriv ?_
  ring

private theorem angleU {φ t : ℝ} (hp : P φ t ≠ 0) :
    HasDerivAt (fun θ => U θ t) (exp (-t/2) *
      (-cos φ * A (P φ t) - 2 * sin φ * B (P φ t) (Pa φ t) +
      cos φ * C (P φ t) (Pa φ t) (Paa φ t))) φ := by
  have hd := angleP φ t
  have h := (((Real.hasDerivAt_sin φ).neg.fun_mul (ruleA hd hp)).add
    ((Real.hasDerivAt_cos φ).fun_mul (ruleB (q := fun θ => Pa θ t) hd
      (anglePa φ t) hp))).const_mul (exp (-t/2))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hd.continuousAt.eventually_ne hp] with θ hθ
    exact (angleW hθ).deriv
  simp only [Pi.neg_apply]
  ring

variable {φ : ℝ}

private theorem radiusW (hφ : φ ∈ Icc (0:ℝ) (π/2)) (t : ℝ) :
    HasDerivAt (W φ) (exp (-t/2) * cos φ *
      (B (P φ t) (Pt φ t) - A (P φ t) / 2)) t := by
  refine (((width t).mul_const (cos φ)).fun_mul
    (ruleA (radiusP φ t) (P_pos hφ t).ne')).congr_deriv ?_
  ring

private theorem smoothW' (hφ : φ ∈ Icc (0:ℝ) (π/2)) :
    Differentiable ℝ (deriv (W φ)) := by
  rw [show deriv (W φ) = _ from funext fun t => (radiusW hφ t).deriv]
  intro t
  have hd := radiusP φ t
  have hp := (P_pos hφ t).ne'
  exact (((width t).mul_const (cos φ)).fun_mul
    ((ruleB (q := Pt φ) hd (radiusPt φ t) hp).sub
      ((ruleA hd hp).div_const 2))).differentiableAt

private theorem opW (hφ : φ ∈ Icc (0:ℝ) (π/2)) :
    op (3/2) (W φ) = fun t => exp (-t/2) * cos φ *
      (B (P φ t) (Pt φ t) + A (P φ t)) := by
  funext t
  rw [op, (radiusW hφ t).deriv]
  unfold W A
  ring

private theorem opW2 (hφ : φ ∈ Icc (0:ℝ) (π/2)) (t : ℝ) :
    op (3/2) (op (3/2) (W φ)) t = exp (-t/2) * cos φ *
      (C (P φ t) (Pt φ t) (Ptt φ t) + 2 * B (P φ t) (Pt φ t) + A (P φ t)) := by
  have hd := radiusP φ t
  have hp := (P_pos hφ t).ne'
  have h := ((width t).mul_const (cos φ)).fun_mul
    ((ruleB (q := Pt φ) hd (radiusPt φ t) hp).add (ruleA hd hp))
  rw [opW hφ, op]
  simp only [Pi.add_def] at h
  rw [h.deriv]
  ring

private theorem balance {p : ℝ} (hp : p ≠ 0) (x s c : ℝ)
    (he : c^2 + (s+x)^2 = p) :
    -c * A p - 2*s*B p (2*x*c) + c*C p (2*x*c) (-2*x*s) =
      -c * (C p (2*x*(s+x)) (2*x*(s+2*x)) + 2*B p (2*x*(s+x)) + A p) := by
  unfold A B C
  field_simp
  linear_combination 8 * c * x^2 * he

private theorem harmonicW (hφ : φ ∈ Icc (0:ℝ) (π/2)) :
    Q φ = fun t => -op (3/2) (op (3/2) (W φ)) t := by
  funext t
  have hp := (P_pos hφ t).ne'
  have he : cos φ ^ 2 + (sin φ + exp t)^2 = P φ t := by
    unfold P
    linear_combination Real.sin_sq_add_cos_sq φ
  rw [Q, (angleU hp).deriv, opW2 hφ t]
  unfold Pa Paa Pt Ptt
  rw [balance hp (exp t) (sin φ) (cos φ) he]
  ring

/-- The explicit pole potential has the specified radial and angular traces. -/
theorem polar (ha : AngleRegular W U ∧ AngleRegular U Q)
    (hr : ∀ φ ∈ Icc (0:ℝ) (π/2), Rapid (W φ)) : Polar (V 0) g 1 W U Q := by
  refine ⟨ha.1, ha.2, fun _ hφ t => (radiusW hφ t).differentiableAt,
    fun _ hφ => smoothW' hφ, hr, fun _ hφ => harmonicW hφ, ?_, ?_, ?_⟩
  · funext t
    have h0 : (0 : ℝ) ∈ Icc (0:ℝ) (π/2) := ⟨le_rfl, by positivity⟩
    rw [U, (angleW (P_pos h0 t).ne').deriv]
    simp only [P, Pa, sin_zero, cos_zero, center, V, D, B, mul_zero, add_zero,
      mul_one, neg_zero, zero_mul, zero_add, one_pow]
    have hw : exp (-t/2) * exp t = exp (t/2) := by rw [← exp_add]; congr 1; ring
    rw [← hw]
    ring
  · funext t
    simp [W]
  · funext t
    simp [W, g, P, D]

end DSQG.Fisher.Pole
