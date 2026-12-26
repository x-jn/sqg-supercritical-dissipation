/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Balances
public import Mathlib.Analysis.MeanInequalities

/-!
# A spectral inequality at every comparison radius

The difference between the rates of dissipation of mass and Hamiltonian
controls a nonnegative spectral sum. Its equality case is support on one
circle. All quotients below that enter estimates for nonzero data have
strictly positive denominator.
-/

@[expose] public section
noncomputable section
namespace DSQG

/-- The mean radius with respect to the Hamiltonian spectral distribution. -/
def rayleigh (a : Field) : ℝ := mass a / ham a

/-- Mass of the modes strictly below radius R. -/
def lowMass (R : ℝ) (a : Field) : ℝ :=
  ∑' k, if radius k < R then ‖a k‖^2 else 0

/-- The support is contained in a single frequency circle. -/
def OnCircle (C : ℝ) (a : Field) : Prop := ∀ k, a k ≠ 0 → radius k = C

namespace Rayleigh

variable {a : Field} {β C R : ℝ}

theorem mass_sum (ha : Rapid a) : HasSum (fun k => ‖a k‖^2) (mass a) := by
  simpa only [mass, energy, one_mul] using
    (ha.energy_series (m := 0) (w := fun _ => 1) (by simp [weight])).hasSum

theorem ham_sum (ha : Rapid a) :
    HasSum (fun k => (radius k)⁻¹ * ‖a k‖^2) (ham a) :=
  (ha.energy_series (m := 0) (w := fun k => (radius k)⁻¹)
    (by simpa only [weight, pow_zero] using inv_radius_abs_le)).hasSum

theorem massLoss_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) :
    HasSum (fun k => radius k ^ β * ‖a k‖^2) (massLoss β a) := by
  simpa only [massLoss, energy, one_mul] using
    (ha.loss_series hb hu (m := 0) (w := fun _ => 1) (by simp [weight])).hasSum

theorem hamLoss_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) :
    HasSum (fun k => (radius k)⁻¹ * radius k ^ β * ‖a k‖^2) (hamLoss β a) :=
  (ha.loss_series hb hu (m := 0) (w := fun k => (radius k)⁻¹)
    (by simpa only [weight, pow_zero] using inv_radius_abs_le)).hasSum

theorem ham_le_mass (ha : Rapid a) : ham a ≤ mass a :=
  hasSum_le (fun k =>
    mul_le_of_le_one_left (sq_nonneg _) (inv_radius_le k)) (ham_sum ha) (mass_sum ha)

theorem ham_pos (ha : Datum a) (hne : a ≠ 0) : 0 < ham a := by
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hk0 : k ≠ 0 := by rintro rfl; exact hk ha.1.1
  have hr : 0 < radius k := zero_lt_one.trans_le (one_le_radius hk0)
  have hpos := mul_pos (inv_pos.mpr hr) (sq_pos_of_pos (norm_pos_iff.mpr hk))
  exact hpos.trans_le ((ham_sum ha.2).summable.le_tsum k
    (fun i _ => mul_nonneg (inv_nonneg.mpr (radius_nonneg i)) (sq_nonneg _)))

theorem one_le (ha : Datum a) (hne : a ≠ 0) : 1 ≤ rayleigh a :=
  (one_le_div (ham_pos ha hne)).mpr (ham_le_mass ha.2)

theorem quotient_mul (ha : Datum a) : rayleigh a * ham a = mass a := by
  by_cases h : a = 0
  · simp [h, mass, ham, energy]
  exact div_mul_cancel₀ (mass a) (ham_pos ha h).ne'

theorem dispersion_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (C : ℝ) :
    HasSum (fun k => (radius k ^ β - C ^ β) * (1 - C * (radius k)⁻¹) * ‖a k‖^2)
      (massLoss β a - C * hamLoss β a - C ^ β * (mass a - C * ham a)) := by
  refine (((massLoss_sum ha hb hu).sub ((hamLoss_sum ha hb hu).mul_left C)).sub
    (((mass_sum ha).sub ((ham_sum ha).mul_left C)).mul_left (C ^ β))).congr_fun ?_
  intro k
  ring

private theorem dispersion_pos (hb : 0 < β) (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r)
    (hne : r ≠ C) : 0 < (r ^ β - C ^ β) * (1 - C * r⁻¹) := by
  rcases hne.lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_rpow hr.le h hb))
      (sub_neg.mpr (by rw [← div_eq_mul_inv]; exact (one_lt_div hr).mpr h))
  · exact mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hC h hb))
      (sub_pos.mpr (by rw [← div_eq_mul_inv]; exact (div_lt_one hr).mpr h))

private theorem dispersion_nonneg (ha : Datum a) (hb : 0 < β) (hC : 0 ≤ C) (k : Mode) :
    0 ≤ (radius k ^ β - C ^ β) * (1 - C * (radius k)⁻¹) * ‖a k‖^2 := by
  by_cases hk : k = 0
  · simp [hk, ha.1.1]
  by_cases h : radius k = C
  · simp [h]
  exact mul_nonneg (dispersion_pos hb hC (zero_lt_one.trans_le (one_le_radius hk)) h).le
    (sq_nonneg _)

/-- A comparison inequality at every nonnegative test radius C. -/
theorem dispersion (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hC : 0 ≤ C) :
    C ^ β * (mass a - C * ham a) ≤ massLoss β a - C * hamLoss β a := by
  apply sub_nonneg.mp
  rw [← (dispersion_sum ha.2 hb hu C).tsum_eq]
  exact tsum_nonneg (dispersion_nonneg ha hb hC)

theorem dispersion_eq_iff (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hC : 0 ≤ C) :
    massLoss β a - C * hamLoss β a = C ^ β * (mass a - C * ham a) ↔ OnCircle C a := by
  rw [← sub_eq_zero, ← (dispersion_sum ha.2 hb hu C).tsum_eq]
  constructor
  · intro heq k hk
    by_contra hne
    have hk0 : k ≠ 0 := by rintro rfl; exact hk ha.1.1
    have hp := mul_pos (dispersion_pos hb hC (zero_lt_one.trans_le (one_le_radius hk0)) hne)
      (sq_pos_of_pos (norm_pos_iff.mpr hk))
    have hlt := hp.trans_le ((dispersion_sum ha.2 hb hu C).summable.le_tsum k
      (fun i _ => dispersion_nonneg ha hb hC i))
    exact hlt.ne' heq
  · intro h
    apply HasSum.tsum_eq
    refine (hasSum_zero (β := Mode) (α := ℝ)).congr_fun ?_
    intro k
    by_cases hk : a k = 0
    · simp [hk]
    simp [h k hk]

private theorem rayleigh_nonneg (ha : Datum a) : 0 ≤ rayleigh a := by
  by_cases h : a = 0
  · simp [rayleigh, h, mass, energy]
  exact zero_le_one.trans (one_le ha h)

/-- The sign of the covariance of radius⁻¹ and radius^β. -/
theorem covariance (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) :
    hamLoss β a * mass a ≤ ham a * massLoss β a := by
  have h := dispersion ha hb hu (rayleigh_nonneg ha)
  rw [quotient_mul ha, sub_self, mul_zero] at h
  rw [← quotient_mul ha]
  have hH : 0 ≤ ham a := tsum_nonneg
    (fun k => mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg ‖a k‖))
  calc
    _ = ham a * (rayleigh a * hamLoss β a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hH

theorem covariance_eq_iff (ha : Datum a) (hne : a ≠ 0) (hb : 0 < β) (hu : β ≤ 1) :
    hamLoss β a * mass a = ham a * massLoss β a ↔ OnCircle (rayleigh a) a := by
  rw [← dispersion_eq_iff ha hb hu (rayleigh_nonneg ha), quotient_mul ha, sub_self,
    mul_zero, sub_eq_zero]
  rw [← quotient_mul ha]
  constructor
  · intro h
    apply mul_left_cancel₀ (ham_pos ha hne).ne'
    linarith only [h]
  · intro h
    rw [h]
    ring

private theorem tangent (hb : 0 < β) (hu : β ≤ 1) (hC : 0 < C) {r : ℝ} (hr : 0 < r) :
    r⁻¹ * r ^ β ≤ C ^ β * (β / C + (1 - β) * r⁻¹) := by
  have hh := Real.geom_mean_le_arith_mean2_weighted hb.le (sub_nonneg.mpr hu)
    (div_nonneg hr.le hC.le) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, Real.div_rpow hr.le hC.le] at hh
  have hh' := (div_le_iff₀ (Real.rpow_pos_of_pos hC β)).mp hh
  calc
    _ ≤ r⁻¹ * ((β * (r / C) + (1 - β) * 1) * C ^ β) :=
      mul_le_mul_of_nonneg_left hh' (inv_pos.mpr hr).le
    _ = ((r⁻¹ * r) * (β / C) + (1 - β) * r⁻¹) * C ^ β := by ring
    _ = _ := by rw [inv_mul_cancel₀ hr.ne', one_mul, mul_comm]

/-- A scalar tangent inequality permits an infinite sum directly.
The zero mode is harmless because the datum has zero mean. -/
theorem hamLoss_bound (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hC : 0 < C)
    (hbound : mass a ≤ C * ham a) : hamLoss β a ≤ C ^ β * ham a := by
  have h := ((mass_sum ha.2).mul_left (β / C)).add ((ham_sum ha.2).mul_left (1 - β))
  calc
    _ ≤ C ^ β * (β / C * mass a + (1 - β) * ham a) := by
      refine hasSum_le ?_ (hamLoss_sum ha.2 hb hu) (h.mul_left (C ^ β))
      intro k
      by_cases hk : k = 0
      · simp [hk, ha.1.1]
      have hr := zero_lt_one.trans_le (one_le_radius hk)
      refine (mul_le_mul_of_nonneg_right (tangent hb hu hC hr) (sq_nonneg ‖a k‖)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC.le _)
      refine (add_le_add (mul_le_mul_of_nonneg_left hbound
        (div_nonneg hb.le hC.le)) (le_refl _)).trans ?_
      rw [← mul_assoc, div_mul_cancel₀ β hC.ne']
      exact le_of_eq (by ring)

theorem low_sum (ha : Rapid a) (R : ℝ) :
    HasSum (fun k => if radius k < R then ‖a k‖^2 else 0) (lowMass R a) := by
  refine (Summable.of_nonneg_of_le ?_ ?_ (mass_sum ha).summable).hasSum
  · intro k
    split <;> positivity
  · intro k
    split
    · exact le_rfl
    exact sq_nonneg _

/-- A low-frequency projection must retain mass when the quotient is bounded. -/
theorem low_retention (ha : Rapid a) (hR : 0 < R) :
    R * ham a - mass a ≤ (R - 1) * lowMass R a := by
  refine hasSum_le ?_ (((ham_sum ha).mul_left R).sub (mass_sum ha))
    ((low_sum ha R).mul_left (R-1))
  intro k
  split
  · have hi := mul_le_of_le_one_left (sq_nonneg ‖a k‖) (inv_radius_le k)
    linarith only [mul_le_mul_of_nonneg_left hi hR.le]
  · rename_i h
    have hk : R ≤ radius k := le_of_not_gt h
    have hr := hR.trans_le hk
    have hle : R * (radius k)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hr).mpr hk
    linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg ‖a k‖)]

end Rayleigh

end DSQG
