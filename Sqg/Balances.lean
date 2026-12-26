/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Moments
public import Sqg.Differentiation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two balances on a closed interval of smooth existence

All time derivatives below are identities for actual solutions of the unforced
equation, including the dissipative terms. Summability is checked before the
nonlinear term and the dissipative loss are separated.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set

variable {a : Field} {β ν S t : ℝ} {f : History}

theorem inv_radius_le (k : Mode) : (radius k)⁻¹ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  exact inv_le_one_of_one_le₀ (one_le_radius hk)

theorem inv_radius_abs_le (k : Mode) : |(radius k)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (radius_nonneg k))]
  exact inv_radius_le k

theorem Rapid.energy_series (ha : Rapid a) {w : Mode → ℝ} {m : ℕ}
    (hw : ∀ k, |w k| ≤ weight m k) : Summable (fun k => w k * ‖a k‖^2) := by
  have hc : UniformRapid (fun _ => a) 0 :=
    fun l => ⟨_, ha l, fun _ _ _ => le_rfl⟩
  obtain ⟨b, hb, hb'⟩ := hc.energy_majorant hw
  exact hb.of_norm_bounded (hb' 0 ⟨le_rfl, le_rfl⟩)

theorem radius_pow_bound (hb : 0 < β) (hu : β ≤ 1) (k : Mode) :
    radius k ^ β ≤ 1 + radius k := by
  calc
    _ ≤ (1 + radius k) ^ β := Real.rpow_le_rpow (radius_nonneg _)
      (le_add_of_nonneg_left zero_le_one) hb.le
    _ ≤ (1 + radius k) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (radius_nonneg _)) hu
    _ = _ := Real.rpow_one _

theorem Rapid.loss_series (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) :
    Summable (fun k => w k * radius k ^ β * ‖a k‖^2) := by
  apply ha.energy_series (w := fun k => w k * radius k ^ β) (m := m+1)
  intro k
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) β),
    weight, pow_succ]
  exact mul_le_mul (hw k) (radius_pow_bound hb hu k)
    (Real.rpow_nonneg (radius_nonneg k) β) (weight_nonneg _ _)

theorem Solves.datum_at (hf : Solves β ν a f S) (ht : t ∈ Icc 0 S) : Datum (f t) :=
  ⟨hf.reality t ht, hf.rapid.atTime ht⟩

theorem Solves.mode_deriv (hf : Solves β ν a f S) (t : ℝ) (ht : t ∈ Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun s => f s k) (rhs β ν (f t) k) (Icc 0 S) t := by
  obtain ⟨z, hz, hd⟩ := hf.equation t ht k
  unfold rhs adv
  rw [hz.tsum_eq]
  exact hd

theorem Solves.weighted_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => energy w (f s))
      (2 * ((∑' k, w k * pair (f t k) (adv (f t) (f t) k)) -
        ν * energy (fun k => w k * radius k ^ β) (f t))) t :=
  hf.spectral_energy_rate hb hu hw ht

theorem Solves.weighted_continuous (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) :
    ContinuousOn (fun s => energy w (f s)) (Icc 0 S) :=
  energy_continuousOn_of_weight hf.rapid (hf.rapid.rhs hb hu ν) hf.mode_deriv hw

private theorem w_mass (k : Mode) : |(1 : ℝ)| ≤ weight 0 k := by simp [weight]
private theorem w_ham (k : Mode) : |(radius k)⁻¹| ≤ weight 0 k := by
  simpa [weight] using inv_radius_abs_le k

theorem weight_square (m : ℕ) (k : Mode) : |weight m k ^ 2| ≤ weight (m+m) k := by
  rw [abs_of_nonneg (sq_nonneg _), sq, weight, weight, pow_add]

theorem Solves.mass_continuous (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContinuousOn (fun s => mass (f s)) (Icc 0 S) :=
  hf.weighted_continuous hb hu (w := fun _ => 1) w_mass

theorem Solves.ham_continuous (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContinuousOn (fun s => ham (f s)) (Icc 0 S) :=
  hf.weighted_continuous hb hu (w := fun k => (radius k)⁻¹) w_ham

theorem Solves.excess_continuous (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) :
    ContinuousOn (fun s => excess (f s)) (Icc 0 S) :=
  (hf.mass_continuous hb hu).sub (hf.ham_continuous hb hu)

theorem Solves.sob_continuous (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (m : ℕ) :
    ContinuousOn (fun s => sob m (f s)) (Icc 0 S) :=
  hf.weighted_continuous hb hu (w := fun k => weight m k ^ 2) (weight_square m)

theorem Solves.mass_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => mass (f s)) (-2 * ν * massLoss β (f t)) t := by
  obtain ⟨hr, ha⟩ := hf.datum_at (Ioo_subset_Icc_self ht)
  have h := hf.weighted_deriv hb hu (w := fun _ => 1) w_mass ht
  simpa only [mass, massLoss, one_mul, adv_cancel ha ha hr, zero_sub, neg_mul, mul_neg,
    mul_assoc] using h

theorem Solves.ham_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => ham (f s)) (-2 * ν * hamLoss β (f t)) t := by
  obtain ⟨hr, ha⟩ := hf.datum_at (Ioo_subset_Icc_self ht)
  have h := hf.weighted_deriv hb hu (w := fun k => (radius k)⁻¹) w_ham ht
  simpa only [ham, hamLoss, ham_cancel ha hr, zero_sub, neg_mul, mul_neg, mul_assoc] using h

theorem Solves.excess_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => excess (f s)) (-2 * ν * excessLoss β (f t)) t := by
  simpa only [excess, excessLoss, mul_sub, Pi.sub_def] using
    (hf.mass_deriv hb hu ht).sub (hf.ham_deriv hb hu ht)

theorem massLoss_nonneg (β : ℝ) (a : Field) : 0 ≤ massLoss β a :=
  tsum_nonneg (fun _ => mul_nonneg (Real.rpow_nonneg (radius_nonneg _) _) (sq_nonneg _))

theorem hamLoss_nonneg (β : ℝ) (a : Field) : 0 ≤ hamLoss β a :=
  tsum_nonneg (fun _ => mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (radius_nonneg _))
      (Real.rpow_nonneg (radius_nonneg _) _)) (sq_nonneg _))

theorem excessLoss_nonneg (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) :
    0 ≤ excessLoss β a := by
  have hm : Summable (fun k => radius k ^ β * ‖a k‖^2) := by
    simpa only [one_mul] using ha.loss_series hb hu (w := fun _ => 1) w_mass
  have hh := ha.loss_series hb hu (w := fun k => (radius k)⁻¹) w_ham
  refine sub_nonneg.mpr (hh.tsum_le_tsum (fun k => ?_) hm)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.rpow_nonneg (radius_nonneg _) _) (inv_radius_le _))
    (sq_nonneg _)

theorem excess_nonneg (ha : Rapid a) : 0 ≤ excess a := by
  have hm := ha.energy_series (w := fun _ => 1) w_mass
  have hh := ha.energy_series (w := fun k => (radius k)⁻¹) w_ham
  refine sub_nonneg.mpr (hh.tsum_le_tsum (fun k => ?_) hm)
  exact mul_le_mul_of_nonneg_right (inv_radius_le _) (sq_nonneg _)

theorem Solves.mass_antitone (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) : AntitoneOn (fun s => mass (f s)) (Icc 0 S) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (hf.mass_continuous hb hu) (f' := fun s => -2 * ν * massLoss β (f s))
  · rw [interior_Icc]
    exact fun _ ht => (hf.mass_deriv hb hu ht).hasDerivWithinAt
  · intro s _
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith : -2 * ν ≤ 0) (massLoss_nonneg _ _)

theorem Solves.excess_antitone (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) : AntitoneOn (fun s => excess (f s)) (Icc 0 S) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (hf.excess_continuous hb hu) (f' := fun s => -2 * ν * excessLoss β (f s))
  · rw [interior_Icc]
    exact fun _ ht => (hf.excess_deriv hb hu ht).hasDerivWithinAt
  · intro s hs
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith : -2 * ν ≤ 0)
      (excessLoss_nonneg (hf.rapid.atTime (interior_subset hs)) hb hu)

theorem Solves.mass_le (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (ht : t ∈ Icc 0 S) : mass (f t) ≤ mass a := by
  simpa only [hf.initial] using hf.mass_antitone hb hu hn (left_mem_Icc.mpr hf.pos.le) ht ht.1

theorem Solves.excess_le (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (ht : t ∈ Icc 0 S) : excess (f t) ≤ excess a := by
  simpa only [hf.initial] using hf.excess_antitone hb hu hn (left_mem_Icc.mpr hf.pos.le) ht ht.1

end DSQG
