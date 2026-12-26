/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Lifespan
public import Sqg.Fourier.Energy
public import Sqg.Basin
import Mathlib.Tactic.LinearCombination

/-!
# A sufficient condition using only physical data

One may test closeness to any solution of the unit Helmholtz equation.
The reference function is not required to be the orthogonal projection.
All three size tests use integrals of real-valued functions over the cell.
-/

@[expose] public section
noncomputable section
namespace DSQG

def UnitHelmholtz (u : Point → ℝ) : Prop :=
  ∀ x, directionalPower (1,0) 2 u x + directionalPower (0,1) 2 u x + u x = 0

variable {u v : Point → ℝ} {β ν N A : ℝ}

theorem SmoothDatum.sub (hu : SmoothDatum u) (hv : SmoothDatum v) :
    SmoothDatum (fun x => u x - v x) := by
  refine ⟨hu.smooth.sub hv.smooth, fun x k => by rw [hu.periodic x k, hv.periodic x k], ?_⟩
  apply Complex.ofReal_injective
  rw [← coeff_zero,coeff_sub hu.smooth.continuous hv.smooth.continuous,
    hu.toDatum.1.1,hv.toDatum.1.1,sub_zero,Complex.ofReal_zero]

private theorem second_x {a : Field} (ha : Datum a) :
    directionalPower (1,0) 2 (scalar a) = scalar (dx (dx a)) := by
  have e {b : Field} (hb : Datum b) :
      (fun x => fderiv ℝ (scalar b) x (1,0)) = scalar (dx b) := by
    funext x
    simpa only [mul_one,mul_zero,add_zero] using hb.2.fderiv_scalar x (1,0)
  change (fun x => fderiv ℝ (fun y => fderiv ℝ (scalar a) y (1,0)) x (1,0)) = _
  rw [e ha]
  exact e ha.dx

private theorem second_y {a : Field} (ha : Datum a) :
    directionalPower (0,1) 2 (scalar a) = scalar (dy (dy a)) := by
  have e {b : Field} (hb : Datum b) :
      (fun x => fderiv ℝ (scalar b) x (0,1)) = scalar (dy b) := by
    funext x
    simpa only [mul_one,mul_zero,zero_add] using hb.2.fderiv_scalar x (0,1)
  change (fun x => fderiv ℝ (fun y => fderiv ℝ (scalar a) y (0,1)) x (0,1)) = _
  rw [e ha]
  exact e ha.dy

theorem UnitHelmholtz.coeff_vanish (h : UnitHelmholtz v) (hv : SmoothDatum v)
    {k : Mode} (hk : radius k ≠ 1) : coeff v k = 0 := by
  have ha := hv.toDatum
  have he : v = (fun x => (-1 : ℝ) * scalar (dx (dx (coeff v))) x -
      scalar (dy (dy (coeff v))) x) := by
    funext x
    have ht := h x
    rw [← hv.scalar_coeff, second_x ha, second_y ha, hv.scalar_coeff] at ht
    linarith only [ht]
  have hc := congrArg (fun f => coeff f k) he
  change coeff v k = coeff (fun x => (-1 : ℝ) * scalar (dx (dx (coeff v))) x -
      scalar (dy (dy (coeff v))) x) k at hc
  rw [coeff_sub (f := fun x => (-1 : ℝ) * scalar (dx (dx (coeff v))) x)
      (g := scalar (dy (dy (coeff v)))) (continuous_const.mul ha.dx.dx.2.smooth.continuous)
      ha.dy.dy.2.smooth.continuous, coeff_const_mul, ha.dx.dx.coeff_scalar,
    ha.dy.dy.coeff_scalar, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
    dx, dx, dy, dy] at hc
  have hne : (1 : ℂ) - (radius k : ℂ)^2 ≠ 0 := by
    have hh : radius k ^ 2 ≠ 1 := by
      intro he
      apply hk
      nlinarith [radius_nonneg k]
    rw [sub_ne_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one]
    exact fun e => hh (Complex.ofReal_injective e.symm)
  apply (mul_eq_zero.mp (show (1 - (radius k : ℂ)^2) * coeff v k = 0 from ?_)).resolve_left hne
  rw [← Complex.ofReal_pow,radius_sq]
  push_cast
  linear_combination hc - (((k.1 : ℂ)^2 + (k.2 : ℂ)^2) * coeff v k) * Complex.I_sq

theorem SmoothDatum.excess_le_distance (hu : SmoothDatum u) (hv : SmoothDatum v)
    (he : UnitHelmholtz v) : excess (coeff u) ≤ variance (fun x => u x - v x) := by
  have hw : ∀ k : Mode, |(1 : ℝ)| ≤ weight 0 k := by simp [weight]
  have hm := hu.toDatum.2.energy_series hw
  have hd := (hu.sub hv).toDatum.2.energy_series hw
  have hh := hu.toDatum.2.energy_series (w := fun k => (radius k)⁻¹) (m := 0)
    (fun k => by simpa only [weight,pow_zero] using inv_radius_abs_le k)
  rw [variance,(hu.sub hv).parseval,excess,mass,ham,mass,energy,energy,energy,← hm.tsum_sub hh]
  refine (hm.sub hh).tsum_le_tsum (fun k => ?_) hd
  rw [coeff_sub hu.smooth.continuous hv.smooth.continuous]
  by_cases hk : radius k = 1
  · simp [hk]
  rw [he.coeff_vanish hv hk,sub_zero,one_mul]
  exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _))

theorem SmoothDatum.classical_near_helmholtz (h : SmoothDatum u) (hv : SmoothDatum v)
    (he : UnitHelmholtz v) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hN : 1 ≤ N) (hA : 0 < A) (hs : 2^24 * A ≤ ν * N^β)
    (hm : variance u ≤ A^2) (hd : N^4 * variance (fun x => u x - v x) ≤ A^2)
    (hh : derivativeEnergy 5 u < (N^3 * A / 2)^2) :
    ∃ θ, ClassicalGlobal β ν u θ := by
  have hi : InBasin β ν N A (coeff u) := by
    refine ⟨hN,hA,hs,h.parseval.symm.le.trans hm,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left (h.excess_le_distance hv he) (by positivity :
        (0 : ℝ) ≤ N^4)).trans hd
    · apply lt_of_le_of_lt (h.sob_le_derivativeEnergy 5)
      have heq : (512 * N^3 * A)^2 = ((4 : ℝ)^5)^2 * (N^3 * A / 2)^2 := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hh (by positivity)
  obtain ⟨f,hf,_⟩ := global_of_basin hb hu hn h.toDatum hi
  have hθ := hf.toClassical h.toDatum hb hu
  rw [h.scalar_coeff] at hθ
  exact ⟨_,hθ⟩

end DSQG
