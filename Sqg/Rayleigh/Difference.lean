/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Commutator

/-!
# Mass and Hamiltonian balances for a difference of solutions

The two balances use different decompositions of the difference of the
nonlinear terms, so each error is bounded using the same reference solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh
open Set

variable {a b d : Field} {f g : History} {β ν S t : ℝ}

theorem uniform_sub (hg : UniformRapid g S) (hf : UniformRapid f S) :
    UniformRapid (fun u => g u - f u) S := by
  intro m
  obtain ⟨A, hA, ha⟩ := hf m
  obtain ⟨B, hB, hb⟩ := hg m
  refine ⟨_, hB.add hA, fun u hu k => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le (g u k) (f u k))
    (weight_nonneg m k)).trans ?_
  rw [mul_add]
  exact add_le_add (hb u hu k) (ha u hu k)

theorem datum_sub (hb : Datum b) (ha : Datum a) : Datum (b-a) := by
  refine ⟨⟨by simp [hb.1.1, ha.1.1], fun k => ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, hb.1.2, ha.1.2, star_sub]
  · have hf : UniformRapid (fun _ => a) 0 := fun m =>
      ⟨_, ha.2 m, fun _ _ _ => le_refl _⟩
    have hg : UniformRapid (fun _ => b) 0 := fun m =>
      ⟨_, hb.2 m, fun _ _ _ => le_refl _⟩
    exact (uniform_sub hg hf).atTime (left_mem_Icc.mpr le_rfl)

private theorem rhs_diff (ha : Datum a) (hb : Datum b) (β ν : ℝ) (k : Mode) :
    rhs β ν b k - rhs β ν a k =
      adv b (b-a) k + adv (b-a) a k - (decayRate β ν k : ℂ) * (b-a) k ∧
    rhs β ν b k - rhs β ν a k =
      adv a (b-a) k + adv (b-a) b k - (decayRate β ν k : ℂ) * (b-a) k := by
  have h := (datum_sub hb ha).2
  have hm : adv b b k - adv a a k = adv b (b-a) k + adv (b-a) a k := by
    unfold adv
    rw [← (hb.2.summable_interaction hb.2 k).tsum_sub (ha.2.summable_interaction ha.2 k),
      ← (hb.2.summable_interaction h k).tsum_add (h.summable_interaction ha.2 k)]
    refine tsum_congr ?_
    intro p
    simp only [interaction, Pi.sub_apply]
    ring
  have hh : adv b b k - adv a a k = adv a (b-a) k + adv (b-a) b k := by
    unfold adv
    rw [← (hb.2.summable_interaction hb.2 k).tsum_sub (ha.2.summable_interaction ha.2 k),
      ← (ha.2.summable_interaction h k).tsum_add (h.summable_interaction hb.2 k)]
    refine tsum_congr ?_
    intro p
    simp only [interaction, Pi.sub_apply]
    ring
  constructor
  · rw [← hm, rhs, rhs, Pi.sub_apply]
    ring
  · rw [← hh, rhs, rhs, Pi.sub_apply]
    ring

private theorem pair_balance (x y z : ℂ) (r : ℝ) :
    pair x (y + z - (r : ℂ) * x) = pair x y + pair x z - r * ‖x‖^2 := by
  simp only [pair, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem mass_identity (ha : Datum a) (hb : Datum b) (hβ : 0 < β) (hu : β ≤ 1)
    (ν : ℝ) :
    (∑' k, pair ((b-a) k) ((rhs β ν b - rhs β ν a) k)) =
      (∑' k, pair ((b-a) k) (adv (b-a) a k)) - ν * massLoss β (b-a) := by
  have hd := datum_sub hb ha
  have h₁ := summable_pair_adv hb.2 hd.2 hd.2
  have h₂ := summable_pair_adv hd.2 ha.2 hd.2
  have h₃ := (massLoss_sum hd.2 hβ hu).mul_left ν
  calc
    _ = ∑' k, (pair ((b-a) k) (adv b (b-a) k) + pair ((b-a) k) (adv (b-a) a k)
        - ν * (radius k ^ β * ‖(b-a) k‖^2)) := by
      refine tsum_congr (fun k => ?_)
      rw [Pi.sub_apply (rhs _ _ b), (rhs_diff ha hb β ν k).1, pair_balance, decayRate, mul_assoc]
    _ = _ := by
      rw [(h₁.add h₂).tsum_sub h₃.summable, h₁.tsum_add h₂, adv_cancel hb.2 hd.2 hb.1,
        zero_add, h₃.tsum_eq]

theorem ham_identity (ha : Datum a) (hb : Datum b) (hβ : 0 < β) (hu : β ≤ 1)
    (ν : ℝ) :
    (∑' k, (radius k)⁻¹ * pair ((b-a) k) ((rhs β ν b - rhs β ν a) k)) =
      (∑' k, (radius k)⁻¹ * pair ((b-a) k) (adv a (b-a) k)) - ν * hamLoss β (b-a) := by
  have hd := datum_sub hb ha
  have hw : Summable (fun k => |(radius k)⁻¹| * ‖(b-a) k‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun k => mul_le_of_le_one_left (norm_nonneg _) (inv_radius_abs_le k)) hd.2.summable_norm
  have h₁ := summable_weighted_pair_adv ha.2 hd.2 hw
  have h₂ := summable_weighted_pair_adv hd.2 hb.2 hw
  have h₃ := (hamLoss_sum hd.2 hβ hu).mul_left ν
  have h0 : (∑' k, (radius k)⁻¹ * pair ((b-a) k) (adv (b-a) b k)) = 0 := by
    linarith only [ham_skew hd.2 hb.2 hd.2 hd.1 hd.1]
  calc
    _ = ∑' k, ((radius k)⁻¹ * pair ((b-a) k) (adv a (b-a) k) +
        (radius k)⁻¹ * pair ((b-a) k) (adv (b-a) b k) -
        ν * ((radius k)⁻¹ * radius k ^ β * ‖(b-a) k‖^2)) := by
      refine tsum_congr (fun k => ?_)
      rw [Pi.sub_apply (rhs _ _ b), (rhs_diff ha hb β ν k).2, pair_balance, decayRate]
      ring
    _ = _ := by
      rw [(h₁.add h₂).tsum_sub h₃.summable, h₁.tsum_add h₂, h0, add_zero, h₃.tsum_eq]

def diffMassSlope (β ν : ℝ) (a b : Field) : ℝ :=
  2 * ((∑' k, pair ((b-a) k) (adv (b-a) a k)) - ν * massLoss β (b-a))

def diffHamSlope (β ν : ℝ) (a b : Field) : ℝ :=
  2 * ((∑' k, (radius k)⁻¹ * pair ((b-a) k) (adv a (b-a) k)) - ν * hamLoss β (b-a))

theorem mass_slope_le (ha : Datum a) (hb : Datum b) {A : ℝ} (hA : firstMom a ≤ A) :
    diffMassSlope β ν a b ≤ 2 * A * mass (b-a) - 2 * ν * massLoss β (b-a) := by
  have h := (abs_le.mp (mass_error ha.2 (datum_sub hb ha).2)).2.trans
    (mul_le_mul_of_nonneg_right hA (mass_nonneg (b-a)))
  unfold diffMassSlope
  linarith only [h]

theorem ham_slope_ge (ha : Datum a) (hb : Datum b) {A : ℝ} (hA : firstMom a ≤ A) :
    -A * ham (b-a) - 2 * ν * hamLoss β (b-a) ≤ diffHamSlope β ν a b := by
  have hH : 0 ≤ ham (b-a) := tsum_nonneg
    (fun _ => mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))
  have h := abs_le.mp ((ham_error ha (datum_sub hb ha)).trans (mul_le_mul_of_nonneg_right hA hH))
  unfold diffHamSlope
  linarith only [h.1]

theorem diff_deriv (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => mass (g s - f s)) (diffMassSlope β ν (f t) (g t)) t ∧
    HasDerivAt (fun s => ham (g s - f s)) (diffHamSlope β ν (f t) (g t)) t := by
  have hd := uniform_sub hg.rapid hf.rapid
  have hr := uniform_sub (hg.rapid.rhs hb hu ν) (hf.rapid.rhs hb hu ν)
  have hD (s) (hs : s ∈ Icc 0 S) (k) := (hg.mode_deriv s hs k).sub (hf.mode_deriv s hs k)
  have hft := hf.datum_at (Ioo_subset_Icc_self ht)
  have hgt := hg.datum_at (Ioo_subset_Icc_self ht)
  constructor
  · rw [diffMassSlope, ← mass_identity hft hgt hb hu ν]
    simpa only [mass, one_mul] using energy_deriv hd hr hD (w := fun _ => 1) (by simp) ht
  · simpa only [ham, diffHamSlope, ← ham_identity hft hgt hb hu ν]
      using energy_deriv hd hr hD (w := fun k => (radius k)⁻¹) inv_radius_abs_le ht

theorem diff_continuous (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) :
    ContinuousOn (fun s => mass (g s - f s)) (Icc 0 S) ∧
    ContinuousOn (fun s => ham (g s - f s)) (Icc 0 S) := by
  have hd := uniform_sub hg.rapid hf.rapid
  have hr := uniform_sub (hg.rapid.rhs hb hu ν) (hf.rapid.rhs hb hu ν)
  have hD (s) (hs : s ∈ Icc 0 S) (k) := (hg.mode_deriv s hs k).sub (hf.mode_deriv s hs k)
  exact ⟨energy_continuousOn hd hr hD (w := fun _ => 1) (by simp),
    energy_continuousOn hd hr hD (w := fun k => (radius k)⁻¹) inv_radius_abs_le⟩

end DSQG.Rayleigh
