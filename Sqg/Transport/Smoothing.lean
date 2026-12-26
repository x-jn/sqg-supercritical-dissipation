/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Nonlinear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Instantaneous L² to L∞ smoothing on the square torus

At a first positive-time contact the logarithmic derivative of the weight
is at most the damping supplied by the nonlinear maximum inequality.
The spatial drift does not enter this estimate, which applies as well to
a transported component with its own mean-square bound.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a : Field} {β ν S s t r E : ℝ} {f : History}

/-- Rate entering the smoothing estimate, linear in the viscosity. -/
def smoothingRate (β ν : ℝ) : ℝ := ν / ((β/2)⁻¹ * balNorm (β/2))

theorem smoothingRate_pos (hb : 0 < β) (hu : β < 2) (hn : 0 < ν) :
    0 < smoothingRate β ν :=
  div_pos hn (mul_pos (by positivity) (balNorm_pos ⟨by linarith, by linarith⟩))

private def smoothWeight (β ν s r : ℝ) : ℝ :=
  (smoothingRate β ν * (r-s)) ^ ((β/2)⁻¹)

private theorem smoothWeight_pos (hb : 0 < β) (hu : β < 2) (hn : 0 < ν) (hr : s < r) :
    0 < smoothWeight β ν s r :=
  Real.rpow_pos_of_pos (mul_pos (smoothingRate_pos hb hu hn) (sub_pos.mpr hr)) _

private theorem smoothWeight_deriv (hb : 0 < β) (hu : β < 2) (hn : 0 < ν) (hr : s < r) :
    HasDerivAt (smoothWeight β ν s)
      (ν * smoothWeight β ν s r * (smoothWeight β ν s r)⁻¹ ^ (β/2) / balNorm (β/2)) r := by
  have hB : 0 < balNorm (β/2) := balNorm_pos ⟨by linarith, by linarith⟩
  have hz := mul_pos (smoothingRate_pos hb hu hn) (sub_pos.mpr hr)
  have hd := (((hasDerivAt_id r).sub_const s).const_mul (smoothingRate β ν)).rpow_const
    (p := (β/2)⁻¹) (Or.inl hz.ne')
  convert hd using 1
  · rfl
  simp only [smoothWeight, id_eq, mul_one]
  rw [Real.inv_rpow (Real.rpow_nonneg hz.le _), Real.rpow_inv_rpow hz.le (by positivity),
    Real.rpow_sub_one hz.ne']
  have hrate : smoothingRate β ν * (β/2)⁻¹ = ν / balNorm (β/2) := by
    unfold smoothingRate
    field_simp
  rw [hrate]
  ring

private theorem smooth_contact (hb : 0 < β) (hu : β < 2) (hn : 0 < ν)
    (hr : s < r) (hd : Datum (f r)) (hE : mass (f r) ≤ E)
    {x v : Point} (hm : ∀ y, |scalar (f r) y| ≤ |scalar (f r) x|)
    (hp : HasDerivWithinAt (fun u => scalar (f u) x)
      (-(fderiv ℝ (scalar (f r)) x v) - ν * scalar (diss β (f r)) x) (Icc s t) r)
    (hhi : 1024 * E < smoothWeight β ν s r * (scalar (f r) x)^2) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt
      (fun u => smoothWeight β ν s u * (scalar (f u) x)^2) d (Icc s t) r := by
  have hw := smoothWeight_pos hb hu hn hr
  have hB : 0 < balNorm (β/2) := balNorm_pos ⟨by linarith, by linarith⟩
  have hM : 1024 * (smoothWeight β ν s r)⁻¹ * mass (f r) ≤ (scalar (f r) x)^2 := by
    rw [mul_comm (1024 : ℝ), mul_assoc, inv_mul_le_iff₀ hw]
    exact (mul_le_mul_of_nonneg_left hE (by norm_num)).trans hhi.le
  have hdis := hd.diss_product_of_mass hb hu hm (inv_pos.mpr hw) hM
  rw [fderiv_at_abs_max hm, show ∀ z : Point, (0 : Point →L[ℝ] ℝ) z = 0 from fun _ => rfl,
    neg_zero, zero_sub] at hp
  have hder := (smoothWeight_deriv hb hu hn hr).hasDerivWithinAt (s := Icc s t)
  refine ⟨_, ?_, hder.fun_mul (hp.fun_pow 2)⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  simp only [one_div]
  linarith only [mul_le_mul_of_nonneg_left hdis (mul_nonneg hn.le hw.le)]

/-- Mean-square smoothing for an arbitrary drift and any 0 < β < 2.
The mean-zero assumption is part of the physical Fourier datum. -/
theorem transport_smoothing {v : ℝ → Point → Point}
    (hb : 0 < β) (hu : β < 2) (hn : 0 < ν) (hst : s ≤ t)
    (hf : ∀ r ∈ Icc s t, Datum (f r)) (hE : ∀ r ∈ Icc s t, mass (f r) ≤ E)
    (hc : ContinuousOn (fun z : ℝ × Point => scalar (f z.1) z.2) (Icc s t ×ˢ periodSquare))
    (hp : ∀ r ∈ Icc s t, ∀ x, HasDerivWithinAt (fun u => scalar (f u) x)
      (-(fderiv ℝ (scalar (f r)) x (v r x)) - ν * scalar (diss β (f r)) x) (Icc s t) r)
    (x : Point) :
    (smoothingRate β ν * (t-s)) ^ (β⁻¹) * |scalar (f t) x| ≤ 32 * Real.sqrt E := by
  have hEn : 0 ≤ E := le_trans
    (show 0 ≤ mass (f s) from tsum_nonneg (fun _ => mul_nonneg zero_le_one (sq_nonneg _)))
    (hE s (left_mem_Icc.mpr hst))
  let G := fun r y => smoothWeight β ν s r * (scalar (f r) y)^2
  have hmax : G t x ≤ 1024 * E := by
    refine comparison_on_square_of_gt (G := G) hst ?_ ?_ ?_ ?_ x
    · have hw : Continuous (fun z : ℝ × Point => smoothWeight β ν s z.1) := by
        unfold smoothWeight
        exact (continuous_const.mul (continuous_fst.sub continuous_const)).rpow_const
          (fun _ => Or.inr (by positivity))
      exact hw.continuousOn.mul (hc.pow 2)
    · intro r hr y
      obtain ⟨z, hz, hzy⟩ := (hf r hr).2.exists_in_square y
      exact ⟨z, hz, by simp only [G, hzy]⟩
    · intro r hr hrs y hhi hm
      have hw := smoothWeight_pos hb hu hn hrs
      have hq := fun z => sq_le_sq.mp ((mul_le_mul_iff_right₀ hw).mp (hm z))
      exact smooth_contact hb hu hn hrs (hf r hr) (hE r hr) hq (hp r hr y) hhi
    · intro y
      simp only [G, smoothWeight, sub_self, mul_zero, Real.zero_rpow (by positivity :
        (β/2)⁻¹ ≠ 0), zero_mul]
      positivity
  apply le_of_sq_le_sq _ (by positivity)
  have hz := mul_nonneg (smoothingRate_pos hb hu hn).le (sub_nonneg.mpr hst)
  rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hEn, ← Real.rpow_mul_natCast hz, Nat.cast_ofNat,
    show β⁻¹ * 2 = (β/2)⁻¹ by field_simp]
  rw [show (32 : ℝ)^2 = 1024 by norm_num]
  exact hmax

/-- Unconditional L² to L∞ bound for every smooth unforced solution.
No coefficient or amplitude restriction enters the rate. -/
theorem Solves.smoothing (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S) (x : Point) :
    (smoothingRate β ν * (t-s)) ^ (β⁻¹) * |scalar (f t) x| ≤ 32 * Real.sqrt (mass (f s)) := by
  have hst' : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs ht
  exact transport_smoothing (v := fun r => flow (f r)) hb (by linarith) hn hst
    (fun _ hr => hf.datum_at (hst' hr))
    (fun _ hr => hf.mass_antitone hb hu hn (hst' (left_mem_Icc.mpr hst)) (hst' hr) hr.1)
    (hf.scalar_on_square.mono (Set.prod_mono hst' (Subset.refl periodSquare)))
    (fun _ hr y => (hf.transport hb hu (hst' hr) y).mono hst') x

end DSQG
