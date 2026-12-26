/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Predictor
public import Sqg.Rayleigh.Backward

/-!
# Perturbation of the two differential inequalities by a residual
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

open Set

variable {a b c : Field} {f g e : History} {β ν T S A B r : ℝ} {w : Mode → ℝ}

def work (w : Mode → ℝ) (a b : Field) : ℝ :=
  2 * ∑' k, w k * pair (a k) (b k)

private theorem pair_sum (ha : Rapid a) (hb : Rapid b) (hw : ∀ k, |w k| ≤ 1) :
    Summable (fun k => w k * pair (a k) (b k)) := by
  obtain ⟨u,hu,h⟩ := (const_rapid ha 0).pair_majorant (const_rapid hb 0)
    (w:=w) (m:=0) (by simpa only [weight, pow_zero] using hw)
  exact hu.of_norm_bounded (h 0 (left_mem_Icc.mpr le_rfl))

private theorem work_sub (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) (hw : ∀ k, |w k| ≤ 1) :
    work w a (b-c) = work w a b - work w a c := by
  rw [work, work, work, ← mul_sub, ← (pair_sum ha hb hw).tsum_sub (pair_sum ha hc hw)]
  congr 1
  refine tsum_congr ?_
  intro k
  simp [Pi.sub_apply, pair, mul_sub]

private theorem work_le (ha : Rapid a) (hb : Rapid b) (hw : ∀ k, |w k| ≤ 1)
    (hw' : ∀ k, 0 ≤ w k) :
    |work w a b| ≤ energy w a + mass b := by
  have hs := pair_sum ha hb hw
  have hw₀ : ∀ k, |w k| ≤ weight 0 k := by simpa only [weight, pow_zero] using hw
  rw [work, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have habs := norm_tsum_le_tsum_norm hs.norm
  simp only [Real.norm_eq_abs] at habs
  refine (mul_le_mul_of_nonneg_left habs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine hasSum_le ?_ (hs.abs.hasSum.mul_left 2)
    ((ha.energy_series hw₀).hasSum.add (mass_sum hb))
  intro k
  have hp : |pair (a k) (b k)| ≤ ‖a k‖ * ‖b k‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  have h := mul_le_mul_of_nonneg_left
    (show 2 * |pair (a k) (b k)| ≤ ‖a k‖^2 + ‖b k‖^2 by
      linarith only [hp, sq_nonneg (‖a k‖ - ‖b k‖)]) (hw' k)
  have h' := mul_le_of_le_one_left (sq_nonneg ‖b k‖) ((le_abs_self _).trans (hw k))
  rw [abs_mul, abs_of_nonneg (hw' k)]
  linarith only [h,h']

theorem mass_smul (a : Field) (r : ℝ) : mass (r • a) = r^2 * mass a := by
  simp only [mass, energy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    one_mul, tsum_mul_left]

def perturbedMass (β ν : ℝ) (a b c : Field) : ℝ :=
  diffMassSlope β ν a b - work (fun _ => 1) (b-a) c

def perturbedHam (β ν : ℝ) (a b c : Field) : ℝ :=
  diffHamSlope β ν a b - work (fun k => (radius k)⁻¹) (b-a) c

theorem perturbed_bounds (ha : Datum a) (hb : Datum b) (hc : Rapid c)
    (hB : 0 ≤ B) (hA : firstMom a ≤ A) (h : mass c ≤ B * ham (b-a)) :
    perturbedMass β ν a b c ≤ 2 * (A+1+B) * mass (b-a) - 2 * ν * massLoss β (b-a) ∧
    -(A+1+B) * ham (b-a) - 2 * ν * hamLoss β (b-a) ≤ perturbedHam β ν a b c := by
  have hd := (datum_sub hb ha).2
  have hwM : |work (fun _ => 1) (b-a) c| ≤ mass (b-a) + mass c :=
    work_le hd hc (by simp) (by simp)
  have hwH : |work (fun k => (radius k)⁻¹) (b-a) c| ≤ ham (b-a) + mass c :=
    work_le hd hc inv_radius_abs_le (fun _ => inv_nonneg.mpr (radius_nonneg _))
  constructor
  · unfold perturbedMass
    have h' := h.trans (mul_le_mul_of_nonneg_left (ham_le_mass hd) hB)
    have h₀ := mass_nonneg (b-a)
    linarith only [mass_slope_le (β:=β) (ν:=ν) ha hb hA, (abs_le.mp hwM).1,
      h', h₀, mul_nonneg hB h₀]
  · unfold perturbedHam
    linarith only [ham_slope_ge (β:=β) (ν:=ν) ha hb hA, (abs_le.mp hwH).2, h]

theorem perturbed_deriv (hg : Solves β ν a g S) (hb : 0 < β) (hu : β ≤ 1)
    (hf : Jet T f) (he : Jet T e)
    (hD : ∀ t k, HasDerivAt (fun s => f s k) (rhs β ν (f t) k + e t k) t)
    (hS : S ≤ T) {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => mass (g s - f s)) (perturbedMass β ν (f t) (g t) (e t)) t ∧
    HasDerivAt (fun s => ham (g s - f s)) (perturbedHam β ν (f t) (g t) (e t)) t := by
  have shrink {F : History} (hF : Jet T F) : UniformRapid F S := by
    intro m
    obtain ⟨u,hu',h⟩ := hF.uniform m
    exact ⟨_,hu',fun s hs => h s ⟨hs.1,hs.2.trans hS⟩⟩
  have hd := uniform_sub hg.rapid (shrink hf)
  have hr := uniform_sub (hg.rapid.rhs hb hu ν) ((shrink hf).rhs hb hu ν)
  have hE := shrink he
  have h₀ (s) (hs : s ∈ Icc 0 S) (k) :
      HasDerivWithinAt (fun u => (g u - f u) k)
        ((rhs β ν (g s) - rhs β ν (f s) - e s) k) (Icc 0 S) s := by
    simpa only [Pi.sub_apply, sub_add_eq_sub_sub] using!
      (hg.mode_deriv s hs k).sub (hD s k).hasDerivWithinAt
  have ht' := Ioo_subset_Icc_self ht
  have h (w : Mode → ℝ) (hw : ∀ k, |w k| ≤ 1) :
      HasDerivAt (fun s => energy w (g s - f s))
        (work w (g t - f t) (rhs β ν (g t) - rhs β ν (f t))
          - work w (g t - f t) (e t)) t := by
    rw [← work_sub (hd.atTime ht') (hr.atTime ht') (hE.atTime ht') hw]
    exact energy_deriv hd (uniform_sub hr hE) h₀ hw ht
  constructor
  · rw [perturbedMass, diffMassSlope, ← mass_identity (hf.datum t) (hg.datum_at ht') hb hu ν]
    simpa only [mass, work, one_mul] using h (fun _ => 1) (by simp)
  · rw [perturbedHam, diffHamSlope, ← ham_identity (hf.datum t) (hg.datum_at ht') hb hu ν]
    exact h _ inv_radius_abs_le

end DSQG.Rayleigh
