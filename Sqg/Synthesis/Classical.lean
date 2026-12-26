/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Outside
public import Sqg.Fourier.Basin
import Mathlib.Tactic.LinearCombination

/-!
# Physical reference fields and classical solutions

The reference may be any periodic Laplace eigenfunction or a shear in any
direction. Its amplitude and frequency are unrestricted. A fixed bound
on the fifth derivative energy of the perturbation gives a neighborhood in
the physical mean-square distance. The earlier scale test also applies
without a prescribed derivative energy bound.
-/

@[expose] public section
noncomputable section
namespace DSQG

/-- A real-space condition covering parallel and circular Fourier support. -/
def LinearReference (v : Point → ℝ) : Prop :=
  (∃ d : Point, d ≠ 0 ∧ ∀ x, fderiv ℝ v x d = 0) ∨
  (∃ μ : ℝ, ∀ x, directionalPower (1,0) 2 v x + directionalPower (0,1) 2 v x + μ*v x = 0)

variable {v u : Point → ℝ} {β ν B G H : ℝ}

private theorem shear_support (hv : SmoothDatum v) (d : Point) (he : ∀ x, fderiv ℝ v x d = 0)
    {k : Mode} (hk : coeff v k ≠ 0) : d.1*k.1 + d.2*k.2 = 0 := by
  have ha := hv.toDatum
  have h : (fun x => d.1 * scalar (dx (coeff v)) x) =
      (fun x => (-d.2) * scalar (dy (coeff v)) x) := by
    funext x
    have hd := ha.2.fderiv_scalar x d
    rw [hv.scalar_coeff, he] at hd
    linarith only [hd]
  have hc := congrArg (fun f => coeff f k) h
  change coeff (fun x => d.1 * scalar (dx (coeff v)) x) k =
      coeff (fun x => (-d.2) * scalar (dy (coeff v)) x) k at hc
  rw [coeff_const_mul, coeff_const_mul, ha.dx.coeff_scalar, ha.dy.coeff_scalar,
    Complex.real_smul, Complex.real_smul, dx, dy, Complex.ofReal_neg] at hc
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  apply (mul_eq_zero.mp (show ((d.1*k.1 + d.2*k.2 : ℝ) : ℂ) *
      (Complex.I * coeff v k) = 0 from ?_)).resolve_right (mul_ne_zero Complex.I_ne_zero hk)
  push_cast
  linear_combination hc

private theorem eigen_support (hv : SmoothDatum v) (μ : ℝ)
    (he : ∀ x, directionalPower (1,0) 2 v x + directionalPower (0,1) 2 v x + μ*v x = 0)
    {k : Mode} (hk : coeff v k ≠ 0) : radius k^2 = μ := by
  have ha := hv.toDatum
  have h : (fun x => μ*v x) = (fun x => (-1 : ℝ) * scalar (dx (dx (coeff v))) x -
      scalar (dy (dy (coeff v))) x) := by
    have X {a : Field} (ha : Datum a) :
        (fun x => fderiv ℝ (scalar a) x (1,0)) = scalar (dx a) := by
      funext x
      simpa only [mul_one, mul_zero, add_zero] using ha.2.fderiv_scalar x (1,0)
    have Y {a : Field} (ha : Datum a) :
        (fun x => fderiv ℝ (scalar a) x (0,1)) = scalar (dy a) := by
      funext x
      simpa only [mul_one, mul_zero, zero_add] using ha.2.fderiv_scalar x (0,1)
    funext x
    have h' := he x
    change fderiv ℝ (fun y => fderiv ℝ v y (1,0)) x (1,0) +
      fderiv ℝ (fun y => fderiv ℝ v y (0,1)) x (0,1) + μ*v x = 0 at h'
    have hxx := congrFun (X ha.dx) x
    have hyy := congrFun (Y ha.dy) x
    rw [← hv.scalar_coeff, X ha, Y ha, hv.scalar_coeff] at h'
    linarith only [h', hxx, hyy]
  have hc := congrArg (fun f => coeff f k) h
  change coeff (fun x => μ*v x) k =
    coeff (fun x => (-1 : ℝ)*scalar (dx (dx (coeff v))) x - scalar (dy (dy (coeff v))) x) k at hc
  rw [coeff_const_mul, coeff_sub (f := fun x => (-1 : ℝ)*scalar (dx (dx (coeff v))) x)
    (g := scalar (dy (dy (coeff v)))) (continuous_const.mul ha.dx.dx.2.smooth.continuous)
    ha.dy.dy.2.smooth.continuous, coeff_const_mul, ha.dx.dx.coeff_scalar, ha.dy.dy.coeff_scalar,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
    dx, dx, dy, dy] at hc
  apply Complex.ofReal_injective
  symm
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((μ : ℂ) - (↑(radius k^2) : ℂ)) * coeff v k = 0
    from ?_)).resolve_right hk
  rw [radius_sq]
  push_cast
  linear_combination hc - (((k.1 : ℂ)^2 + (k.2 : ℂ)^2) * coeff v k) * Complex.I_sq

theorem LinearReference.noTransfer (he : LinearReference v) (hv : SmoothDatum v) :
    NoTransfer (coeff v) := by
  intro p q hp hq
  rcases he with ⟨d,hd,h⟩|⟨μ,h⟩
  · left
    have h1 := shear_support hv d h hp
    have h2 := shear_support hv d h hq
    by_cases hd1 : d.1 = 0
    · have hd2 : d.2 ≠ 0 := fun e => hd (Prod.ext hd1 e)
      apply (mul_eq_zero.mp (show d.2 * wedge p q = 0 from ?_)).resolve_left hd2
      unfold wedge
      linear_combination (p.1 : ℝ)*h2 - (q.1 : ℝ)*h1
    · apply (mul_eq_zero.mp (show d.1 * wedge p q = 0 from ?_)).resolve_left hd1
      unfold wedge
      linear_combination (q.2 : ℝ)*h1 - (p.2 : ℝ)*h2
  · right
    exact (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp
      ((eigen_support hv μ h hp).trans (eigen_support hv μ h hq).symm)

theorem Decays.classical (h : Decays β ν G H (coeff u)) (hu : SmoothDatum u)
    (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ θ, ClassicalGlobal β ν u θ ∧ ∀ t, 0 ≤ t → ∀ x,
      |θ t x| ≤ G*Real.exp (-(ν*t)) ∧
      ‖fderiv ℝ (θ t) x‖ ≤ 2*(G*Real.exp (-(ν*t))) := by
  obtain ⟨f,hf,hb⟩ := h.physical
  have hc := hf.toClassical hu.toDatum hβ hβ'
  rw [hu.scalar_coeff] at hc
  exact ⟨_,hc,fun t ht x => ⟨(hb t ht x).1,(hb t ht x).2.2.1⟩⟩

private theorem energy_split {a b : Field} (ha : Rapid a) (hb : Rapid b)
    (hd : Rapid (b-a)) : sob 5 b ≤ 2 * (sob 5 a + sob 5 (b-a)) := by
  have hsum (c : Field) (hc : Rapid c) :=
    hc.energy_series (w := fun k => weight 5 k ^ 2) (weight_square 5)
  refine hasSum_le (fun k => ?_) (hsum _ hb).hasSum
    (((hsum _ ha).hasSum.add (hsum _ hd).hasSum).mul_left 2)
  have h : ‖b k‖ ≤ ‖a k‖ + ‖(b-a) k‖ := by
    simpa only [Pi.sub_apply, add_sub_cancel] using norm_add_le (a k) (b k-a k)
  have h' : ‖b k‖^2 ≤ 2 * (‖a k‖^2 + ‖(b-a) k‖^2) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖a k‖ - ‖(b-a) k‖)]
  exact (mul_le_mul_of_nonneg_left h' (sq_nonneg (weight 5 k))).trans_eq (by ring)

theorem LinearReference.classical_neighborhood (he : LinearReference v) (hv : SmoothDatum v)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hn : 0 < ν) (hB : 0 ≤ B) :
    ∃ ε P : ℝ, 0 < ε ∧ 0 < P ∧ ∀ u, SmoothDatum u →
      derivativeEnergy 5 (fun x => u x - v x) ≤ B^2 → variance (fun x => u x - v x) ≤ ε →
      ∃ θ, ClassicalGlobal β ν u θ ∧ ∀ t, 0 ≤ t → ∀ x,
        |θ t x| ≤ P*Real.exp (-(ν*t)) ∧
        ‖fderiv ℝ (θ t) x‖ ≤ 2*(P*Real.exp (-(ν*t))) := by
  have ha := (he.noTransfer hv).decays hv.toDatum hβ hβ' hn
  let M := 2 * (sob 5 (coeff v) + ((4 : ℝ)^5)^2 * B^2)
  have hM : 0 ≤ M := by
    have h0 : 0 ≤ sob 5 (coeff v) := tsum_nonneg fun _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (add_nonneg h0 (mul_nonneg (sq_nonneg _) (pow_nonneg hB 2)))
  obtain ⟨ε,P,Q,hε,hP,_,hnear⟩ := ha.neighborhood hβ hβ' hn
    (tsum_nonneg fun k => mul_nonneg (weight_nonneg 1 k) (norm_nonneg _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg M)
  refine ⟨ε,P,hε,hP,fun u hu hh hd => ?_⟩
  have hs := ((hu.sub hv).sob_le_derivativeEnergy 5).trans
    (mul_le_mul_of_nonneg_left hh (sq_nonneg ((4:ℝ)^5)))
  have hcoeff : coeff (fun x => u x - v x) = coeff u - coeff v :=
    funext (coeff_sub hu.smooth.continuous hv.smooth.continuous)
  rw [variance,(hu.sub hv).parseval,hcoeff] at hd
  have hr := (hu.sub hv).toDatum.2
  rw [hcoeff] at hr hs
  have hs' : sob 5 (coeff u) ≤ (Real.sqrt M)^2 := by
    rw [Real.sq_sqrt hM]
    exact (energy_split hv.toDatum.2 hu.toDatum.2 hr).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (by norm_num))
  exact (hnear _ hu.toDatum hs' hd).classical hu hβ hβ'

end DSQG
