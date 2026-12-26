/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Extremum
import Mathlib.Tactic.LinearCombination

/-!
# A positive elliptic resolvent

The spectral resolvent (λ − Δ)⁻¹ is represented by an absolutely convergent
series. The usual second derivative test controls it at its spatial maximum.
-/

@[expose] public section
noncomputable section
namespace DSQG

variable {a : Field} {t : ℝ}

/-- In applications t is the positive resolvent parameter, independent of time. -/
def ellRes (t : ℝ) (a : Field) : Field :=
  fun k => (((t + radius k ^ 2)⁻¹ : ℝ) : ℂ) * a k

theorem Rapid.ellRes (ha : Rapid a) (ht : 0 < t) : Rapid (DSQG.ellRes t a) := by
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => ?_) ((ha m).mul_left t⁻¹)
  rw [DSQG.ellRes, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ht (le_add_of_nonneg_right (sq_nonneg _)))
    (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))

private theorem ellRes_mode (ht : 0 < t) (a : Field) (k : Mode) :
    (t : ℂ) * ellRes t a k -
      (DSQG.dx (DSQG.dx (ellRes t a)) k + dy (DSQG.dy (ellRes t a)) k) = a k := by
  have h : (t + radius k ^ 2 : ℝ) ≠ 0 := by positivity
  calc
    _ = ((t + radius k ^ 2 : ℝ) : ℂ) * ellRes t a k := by
      simp only [dx, dy, radius_sq, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_intCast]
      linear_combination -((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * ellRes t a k * Complex.I_sq
    _ = a k := by
      rw [ellRes, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_mul]

/-- Resolvent equation in physical space. -/
theorem Rapid.resolvent_identity (ha : Rapid a) (ht : 0 < t) (x : Point) :
    t * scalar (DSQG.ellRes t a) x -
      (scalar (DSQG.dx (DSQG.dx (DSQG.ellRes t a))) x + scalar (DSQG.dy (DSQG.dy (DSQG.ellRes t a))) x) =
      scalar a x := by
  have hb := ha.ellRes ht
  have h := ((hb.hasSum_synth x).mul_left (t : ℂ)).sub
    ((hb.dx.dx.hasSum_synth x).add (hb.dy.dy.hasSum_synth x))
  have hx : ((t : ℂ) * synth (DSQG.ellRes t a) x -
      (synth (DSQG.dx (DSQG.dx (DSQG.ellRes t a))) x + synth (DSQG.dy (DSQG.dy (DSQG.ellRes t a))) x)) =
       synth a x := by
    refine (h.congr_fun (g := fun k => a k * phase k x) ?_).unique (ha.hasSum_synth x)
    intro k
    rw [← ellRes_mode ht a k]
    ring
  simpa only [scalar, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using
    congrArg Complex.re hx

theorem Rapid.resolvent_at_max (ha : Rapid a) (ht : 0 < t) {x : Point}
    (hm : ∀ z, scalar a z ≤ scalar a x) :
    t * scalar (DSQG.ellRes t a) x ≤ scalar a x := by
  have hb := ha.ellRes ht
  obtain ⟨y, hy⟩ := hb.exists_scalar_max
  calc
    _ ≤ t * scalar (DSQG.ellRes t a) y := mul_le_mul_of_nonneg_left (hy x) ht.le
    _ ≤ scalar a y := by
      rw [← ha.resolvent_identity ht y]
      exact (le_sub_self_iff _).mpr (hb.laplacian_at_max hy)
    _ ≤ _ := hm y

end DSQG
