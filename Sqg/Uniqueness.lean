/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cancellation
public import Sqg.Differentiation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability and uniqueness on a closed time interval

With the period fixed at 2π, the first nonzero dissipation frequency is one.
For solutions f and g we bound the growth of the squared ℓ² distance by twice
the first absolute Fourier moment of f minus twice the viscosity. No bound on
the size of g enters the exponent.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {β ν S : ℝ} {a b d : Field} {f g : History}

namespace Stability

private theorem rapidDiff (hg : UniformRapid g S) (hf : UniformRapid f S) :
    UniformRapid (fun t => g t - f t) S := by
  intro m
  obtain ⟨B, hB, hgb⟩ := hg m
  obtain ⟨A, hA, hfa⟩ := hf m
  refine ⟨_, hB.add hA, fun t ht k => ?_⟩
  simp only [Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_nonneg m k)).trans ?_
  rw [mul_add]
  exact add_le_add (hgb t ht k) (hfa t ht k)

private theorem squareSum (ha : Rapid a) : Summable (fun k => ‖a k‖ ^ 2) := by
  have h := ha.summable_norm
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun k => ?_) (h.mul_left (∑' j, ‖a j‖))
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.le_tsum k (fun _ _ => norm_nonneg _)) (norm_nonneg _)

private theorem pairSum (ha : Rapid a) (hb : Rapid b) :
    Summable (fun k => pair (a k) (b k)) := by
  have h := ha.summable_norm
  refine (hb.summable_norm.mul_left (∑' j, ‖a j‖)).of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, pair]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (h.le_tsum k (fun _ _ => norm_nonneg _)) (norm_nonneg _)

private theorem onePair (a b : Field) (q p : Mode) :
    pair (a (q + p)) (interaction a b (q + p) p) ≤
      ((‖a (q + p)‖ ^ 2 + ‖a p‖ ^ 2) / 2) * (radius q * ‖b q‖) := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_star]
  refine (mul_le_mul_of_nonneg_left (norm_interaction_le a b _ _) (norm_nonneg _)).trans ?_
  rw [add_sub_cancel_right, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (radius_nonneg _) (norm_nonneg _))
  linarith only [sq_nonneg (‖a (q + p)‖ - ‖a p‖)]

private def shift : Mode × Mode ≃ Mode × Mode where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem advBound (ha : Rapid a) (hb : Rapid b) :
    (∑' k, pair (a k) (adv a b k)) ≤ (∑' q, radius q * ‖b q‖) * mass a := by
  have hs := summable_triad ha hb ha
  let F := fun kp : Mode × Mode => pair (a kp.1) (interaction a b kp.1 kp.2)
  have ht : Summable (F ∘ shift) := shift.summable_iff.mpr hs
  calc
    (∑' k, pair (a k) (adv a b k)) = ∑' kp, F kp := by
      rw [hs.tsum_prod]
      exact tsum_congr (fun k => pair_adv_tsum ha hb (a k) k)
    _ = ∑' qp, (F ∘ shift) qp := (shift.tsum_eq F).symm
    _ = ∑' q, ∑' p, (F ∘ shift) (q,p) := ht.tsum_prod
    _ ≤ ∑' q, (radius q * ‖b q‖) * mass a := by
      refine ht.prod.tsum_le_tsum (fun q => ?_) (hb.summable_radius.mul_right _)
      have h := squareSum ha
      have hq : Summable (fun p => ‖a (q + p)‖ ^ 2) := (Equiv.addLeft q).summable_iff.mpr h
      have hsum : (∑' p, ‖a (q + p)‖ ^ 2) = ∑' p, ‖a p‖ ^ 2 :=
        (Equiv.addLeft q).tsum_eq (fun p => ‖a p‖^2)
      refine ((ht.prod_factor q).tsum_le_tsum (onePair a b q)
        (((hq.add h).div_const 2).mul_right _)).trans ?_
      rw [tsum_mul_right, tsum_div_const, hq.tsum_add h, hsum]
      simp only [mass, energy, one_mul]
      exact le_of_eq (by ring)
    _ = _ := tsum_mul_right

private theorem rhs_sub (ha : Rapid a) (hb : Rapid b) (hd : Rapid (b - a))
    (β ν : ℝ) (k : Mode) :
    rhs β ν b k - rhs β ν a k =
      adv b (b - a) k + adv (b - a) a k - (decayRate β ν k : ℂ) * (b - a) k := by
  have H : adv b b k - adv a a k = adv b (b - a) k + adv (b - a) a k := by
    unfold adv
    rw [← (hb.summable_interaction hb k).tsum_sub (ha.summable_interaction ha k),
      ← (hb.summable_interaction hd k).tsum_add (hd.summable_interaction ha k)]
    apply tsum_congr
    intro p
    simp only [interaction, Pi.sub_apply]
    ring
  simp only [rhs, Pi.sub_apply]
  rw [show adv b b k = adv b (b - a) k + adv (b - a) a k + adv a a k from
    sub_eq_iff_eq_add.mp H]
  ring

private theorem decay_gap (hb : 0 < β) (hn : 0 < ν) (hd : d 0 = 0) (k : Mode) :
    ν * ‖d k‖ ^ 2 ≤ pair (d k) ((decayRate β ν k : ℂ) * d k) := by
  by_cases h : k = 0
  · simp [h, hd, pair]
  rw [pair, mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hn.le (Real.one_le_rpow (one_le_radius h) hb.le)) (sq_nonneg _)

private theorem comparison {E E' P P' : ℝ → ℝ} {t : ℝ}
    (hc : ContinuousOn E (Icc 0 S)) (hP : ContinuousOn P (Icc 0 S))
    (hd : ∀ r ∈ Ioo 0 S, HasDerivAt E (E' r) r)
    (hdP : ∀ r ∈ Ioo 0 S, HasDerivAt P (P' r) r)
    (hb : ∀ r ∈ Ioo 0 S, E' r ≤ P' r * E r)
    (ht : t ∈ Icc 0 S) : E t ≤ E 0 * Real.exp (P t - P 0) := by
  let F : ℝ → ℝ := fun r => E r * Real.exp (-P r)
  have hF : AntitoneOn F (Icc 0 S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun r => E' r * Real.exp (-P r) + E r * (Real.exp (-P r) * -P' r))
    · exact hc.mul (Real.continuous_exp.comp_continuousOn hP.neg)
    · rw [interior_Icc]
      intro r hr
      exact ((hd r hr).mul (hdP r hr).neg.exp).hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      linarith only [mul_le_mul_of_nonneg_right (hb r hr) (Real.exp_pos (-P r)).le]
  have H := hF (show (0 : ℝ) ∈ Icc 0 S from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  simp only [F, Real.exp_neg, ← div_eq_mul_inv] at H
  rw [Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp (P t)), ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mp H

private theorem diffBound (hβ : 0 < β) (hν : 0 < ν) (ha : Rapid a) (hb : Rapid b)
    (ha₀ : RealMeanZero a) (hb₀ : RealMeanZero b)
    (hd : Rapid (b - a)) (hr : Rapid (rhs β ν b - rhs β ν a)) :
    (∑' k, pair ((b-a) k) ((rhs β ν b - rhs β ν a) k)) ≤
      ((∑' k, radius k * ‖a k‖) - ν) * mass (b-a) := by
  have h₀ : (b-a) 0 = 0 := by simp [ha₀.1, hb₀.1]
  have h₁ := summable_pair_adv hb hd hd
  have h₂ := summable_pair_adv hd ha hd
  have h₃ := (squareSum hd).mul_left ν
  calc
    _ ≤ ∑' k, ((pair ((b-a) k) (adv b (b-a) k) + pair ((b-a) k) (adv (b-a) a k)) -
        ν * ‖(b-a) k‖ ^ 2) := by
      refine (pairSum hd hr).tsum_le_tsum (fun k => ?_) ((h₁.add h₂).sub h₃)
      rw [Pi.sub_apply (rhs _ _ b), rhs_sub ha hb hd β ν]
      simp only [pair, mul_sub, mul_add, Complex.sub_re, Complex.add_re]
      exact sub_le_sub_left (decay_gap hβ hν h₀ k) _
    _ = (∑' k, pair ((b-a) k) (adv (b-a) a k)) - ν * mass (b-a) := by
      rw [(h₁.add h₂).tsum_sub h₃, h₁.tsum_add h₂, adv_cancel hb hd hb₀, zero_add,
        tsum_mul_left]
      simp only [mass, energy, one_mul]
    _ ≤ _ := by
      rw [sub_mul]
      exact sub_le_sub (advBound hd ha) le_rfl

private theorem modeDeriv (hf : Solves β ν a f S)
    (t : ℝ) (ht : t ∈ Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun s => f s k) (rhs β ν (f t) k) (Icc 0 S) t := by
  obtain ⟨z, hz, h⟩ := hf.equation t ht k
  rwa [rhs, adv, hz.tsum_eq]

end Stability

open Stability

/-- One-sided stability in squared ℓ² distance. The first absolute moment
of the reference trajectory alone bounds the growth rate. -/
theorem Solves.l2_stability_of_majorant {P P' : ℝ → ℝ} {t : ℝ}
    (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hp : ContinuousOn P (Icc 0 S))
    (hdp : ∀ s ∈ Ioo 0 S, HasDerivAt P (P' s) s)
    (hM : ∀ s ∈ Ioo 0 S, 2 * ((∑' k, radius k * ‖f s k‖) - ν) ≤ P' s)
    (ht : t ∈ Icc 0 S) :
    mass (g t - f t) ≤ mass (b - a) * Real.exp (P t - P 0) := by
  let d := fun s => g s - f s
  let r := fun s => rhs β ν (g s) - rhs β ν (f s)
  have hd : UniformRapid d S := rapidDiff hg.rapid hf.rapid
  have hr : UniformRapid r S := rapidDiff (hg.rapid.rhs hb hu ν) (hf.rapid.rhs hb hu ν)
  have hder : ∀ s ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun u => d u k) (r s k) (Icc 0 S) s :=
    fun s hs k => (modeDeriv hg s hs k).fun_sub (modeDeriv hf s hs k)
  let E := fun s => mass (d s)
  let E' := fun s => 2 * ∑' k, pair (d s k) (r s k)
  have h1 : ∀ _ : Mode, |(1 : ℝ)| ≤ 1 := fun _ => by simp
  have hc : ContinuousOn E (Icc 0 S) := energy_continuousOn hd hr hder (w := fun _ => 1) h1
  have hE : ∀ s ∈ Ioo 0 S, HasDerivAt E (E' s) s := by
    intro s hs
    simpa only [one_mul, E, E', mass] using energy_deriv hd hr hder (w := fun _ => 1) h1 hs
  have hB : ∀ s ∈ Ioo 0 S, E' s ≤ P' s * E s := by
    intro s hs
    have h := Ioo_subset_Icc_self hs
    have hpos : 0 ≤ E s := tsum_nonneg (fun k => mul_nonneg zero_le_one (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM s hs) hpos)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (diffBound hb hn (hf.rapid.atTime h) (hg.rapid.atTime h)
      (hf.reality s h) (hg.reality s h) (hd.atTime h) (hr.atTime h)) (by norm_num)
  have h0 : E 0 = mass (b - a) := by simp only [E, d, hg.initial, hf.initial]
  rw [← h0]
  exact comparison hc hp hE hdp hB ht

/-- Stability for a constant bound on the reference trajectory. -/
theorem Solves.l2_stability {M t : ℝ} (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hM : ∀ s ∈ Ioo 0 S, (∑' k, radius k * ‖f s k‖) ≤ M)
    (ht : t ∈ Icc 0 S) :
    mass (g t - f t) ≤ mass (b - a) * Real.exp (2 * (M - ν) * t) := by
  let C := 2 * (M - ν)
  have hP : ∀ s ∈ Ioo 0 S, HasDerivAt (fun x => C * x) C s :=
    fun s _ => by simpa using (hasDerivAt_id' s).const_mul C
  simpa only [C, mul_zero, sub_zero] using
    hf.l2_stability_of_majorant (P := fun s => C * s) (P' := fun _ => C) hg hb hu hn
      (continuous_const.mul continuous_id).continuousOn hP
      (fun s hs => mul_le_mul_of_nonneg_left (sub_le_sub (hM s hs) le_rfl) (by norm_num)) ht

/-- Uniqueness of the classical solution, including both time endpoints. -/
theorem Solves.unique (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) : UniqueThrough β ν a f S := by
  intro g hg t ht
  obtain ⟨B, hB, hm⟩ := hf.rapid 1
  have hM : ∀ s ∈ Ioo 0 S, (∑' k, radius k * ‖f s k‖) ≤ ∑' k, B k := by
    intro s hs
    have h := Ioo_subset_Icc_self hs
    refine (hf.rapid.atTime h).summable_radius.tsum_le_tsum (fun k => ?_) hB
    refine le_trans ?_ (hm s h k)
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have h := hf.l2_stability hg hb hu hn hM ht
  simp only [mass, energy, one_mul, sub_self, Pi.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero, zero_mul] at h
  have hs := squareSum ((rapidDiff hg.rapid hf.rapid).atTime ht)
  apply sub_eq_zero.mp
  funext k
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((hs.le_tsum k (fun _ _ => sq_nonneg _)).trans h) (sq_nonneg _)))

end DSQG
