/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Classical
public import Sqg.Balances
public import Sqg.Transport.Maximum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The physical energy equality

Normalized spatial averages over the periodic cell are used for both
the scalar variance and the quadratic dissipation. The time integral
is shown to have a continuous integrand on the entire closed interval.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Filter Set Topology

variable {β ν S t : ℝ} {φ : Point → ℝ} {θ : PhysicalPath}

def variance (u : Point → ℝ) : ℝ := cellMean (fun x => u x ^ 2)

def fractionalLoss (β : ℝ) (u : Point → ℝ) : ℝ :=
  variance (scalar (diss (β/2) (coeff u)))

theorem SmoothDatum.fractionalLoss_eq (hφ : SmoothDatum φ) (hb : 0 < β) :
    fractionalLoss β φ = massLoss β (coeff φ) := by
  have h : 0 ≤ β/2 := by positivity
  rw [fractionalLoss, variance, (hφ.toDatum.diss h).parseval, mass, massLoss, energy, energy]
  apply tsum_congr
  intro k
  rw [one_mul, diss, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) _), mul_pow, sq (radius k ^ (β/2)),
    ← Real.rpow_add_of_nonneg (radius_nonneg k) h h, add_halves]

theorem ClassicalSolves.variance_continuous (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) :
    ContinuousOn (fun t => variance (θ t)) (Icc 0 S) :=
  ((hθ.toSpectral hb).mass_continuous hb hu).congr (fun _ ht => (hθ.slice hb ht).parseval)

theorem ClassicalSolves.fractionalLoss_continuous (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) :
    ContinuousOn (fun t => fractionalLoss β (θ t)) (Icc 0 S) := by
  have hs := (hθ.toSpectral hb).weighted_continuous hb hu
    (m := 1) (w := fun k => radius k ^ β) (fun k => by
      rw [abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) β),weight,pow_one]
      exact radius_pow_bound hb hu k)
  exact hs.congr (fun _ ht => (hθ.slice hb ht).fractionalLoss_eq hb)

theorem ClassicalSolves.variance_deriv (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => variance (θ r)) (-2 * ν * fractionalLoss β (θ t)) t := by
  rw [(hθ.slice hb (Ioo_subset_Icc_self ht)).fractionalLoss_eq hb]
  apply ((hθ.toSpectral hb).mass_deriv hb hu ht).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact (hθ.slice hb hs).parseval

theorem ClassicalSolves.energy_equality (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) (ht : t ∈ Icc 0 S) :
    variance (θ t) + 2 * ν * (∫ s in (0 : ℝ)..t, fractionalLoss β (θ s)) = variance φ := by
  have hs : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl ht.2
  have hc : ContinuousOn (fun s => -2 * ν * fractionalLoss β (θ s)) (Icc 0 t) :=
    continuousOn_const.mul ((hθ.fractionalLoss_continuous hb hu).mono hs)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun s => -2 * ν * fractionalLoss β (θ s)) ht.1
    ((hθ.variance_continuous hb hu).mono hs)
    (fun _ h => hθ.variance_deriv hb hu ⟨h.1,h.2.trans_le ht.2⟩)
    (hc.intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_const_mul,hθ.initial] at hi
  linarith only [hi]

theorem ClassicalSolves.range_principle (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 ≤ ν) {s L U : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S)
    (hinit : ∀ y, θ s y ∈ Icc L U) (x : Point) : θ t x ∈ Icc L U := by
  have hf := hθ.toSpectral hb
  have he := (hθ.slice hb (t := s) ⟨hs,hst.trans ht⟩).scalar_coeff
  have he' := (hθ.slice hb (t := t) ⟨hs.trans hst,ht⟩).scalar_coeff
  rw [← he] at hinit
  rw [← he']
  exact hf.range_principle hb hu hn hs hst ht hinit x

theorem ClassicalSolves.max_decay (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 ≤ ν) {s M : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S)
    (hinit : ∀ y, |θ s y| ≤ M) (x : Point) :
    |θ t x| ≤ M * Real.exp (-(ν * torusDamping β * (t - s))) := by
  have hf := hθ.toSpectral hb
  have he := (hθ.slice hb (t := s) ⟨hs,hst.trans ht⟩).scalar_coeff
  have he' := (hθ.slice hb (t := t) ⟨hs.trans hst,ht⟩).scalar_coeff
  rw [← he] at hinit
  rw [← he']
  exact hf.max_decay hb hu hn hs hst ht hinit x

end DSQG
