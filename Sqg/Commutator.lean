/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cancellation
import Mathlib.Tactic.GCongr

/-!
# A tame estimate for the periodic SQG Fourier commutator

The skew transport of the weighted scalar drops out. The remaining symbol
costs one derivative on either input. We use an absolutely summable majorant
on pairs of frequencies so that changing the order of summation is harmless.
-/

@[expose] public section
noncomputable section

namespace DSQG
namespace Commutator

/-- Positive even at order zero. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | m+1 => (↑m+1) * 2^m

lemma coeff_pos (m : ℕ) : 0 < coeff m := by
  cases m <;> simp only [coeff] <;> positivity

/-- The scalar estimate before substituting the three frequencies. -/
private lemma pow_diff (m : ℕ) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : |z - y| ≤ x) :
    |z^m - y^m| * y ≤ coeff m * (x * y^m + x^m * y) := by
  cases m with
  | zero => simp only [pow_zero, sub_self, abs_zero, zero_mul, coeff]; positivity
  | succ n =>
    have hm : max z y ≤ 2 * max x y := by
      have h₁ : x ≤ max x y := le_max_left _ _
      have h₂ : y ≤ max x y := le_max_right _ _
      exact max_le (by linarith [(abs_sub_le_iff.mp h).1]) (by linarith)
    have hpow : (max x y)^n ≤ x^n + y^n := by
      rw [max_pow_of_nonneg hx hy n]
      exact max_le (le_add_of_nonneg_right (pow_nonneg hy _))
        (le_add_of_nonneg_left (pow_nonneg hx _))
    have h₃ := abs_pow_sub_pow_le z y (n+1)
    rw [Nat.add_sub_cancel, Nat.cast_succ, abs_of_nonneg hz, abs_of_nonneg hy] at h₃
    calc
      _ ≤ (|z - y| * (↑n+1) * (max z y)^n) * y :=
        mul_le_mul_of_nonneg_right h₃ hy
      _ ≤ (x * (↑n+1) * (2 * max x y)^n) * y := by
        have hz' : 0 ≤ max z y := le_trans hz (le_max_left _ _)
        gcongr
      _ = (x * (↑n+1) * (2^n * (max x y)^n)) * y := by rw [mul_pow]
      _ ≤ (x * (↑n+1) * (2^n * (x^n + y^n))) * y := by gcongr
      _ = _ := by rw [coeff, pow_succ x, pow_succ y]; ring

/-- Relabel a mode pair (k,p) by its two inputs (p,k-p). -/
private def inputs : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.2, v.1-v.2)
  invFun v := (v.1+v.2, v.1)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨p,q⟩; simp

/-- Exchange the two inputs, leaving the output unchanged. -/
private def flipInputs : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1, v.1-v.2)
  invFun v := (v.1, v.1-v.2)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨k,p⟩; simp

/-- Set F(k) = (1 + |k|) |a(k)| and G(k) = (1 + |k|)^m |a(k)|.
Each of the four summands sums to the same product. -/
private def majorant (F G : Mode → ℝ) (v : Mode × Mode) : ℝ :=
  (F v.2 * G v.1^2 + F v.2 * G (v.1-v.2)^2 +
    (F (v.1-v.2) * G v.1^2 + F (v.1-v.2) * G v.2^2)) / 2

private lemma majorant_sum {F G : Mode → ℝ}
    (hf : Summable F) (hf₀ : 0 ≤ F) (hg : Summable (fun i => G i^2)) :
    HasSum (majorant F G) (2 * ((∑' i, F i) * (∑' i, G i^2))) := by
  let s := (∑' i, F i) * (∑' i, G i^2)
  have h : HasSum (fun v : Mode × Mode => F v.1 * G v.2^2) s :=
    hf.hasSum.mul hg.hasSum (hf.mul_of_nonneg hg hf₀ (fun i => sq_nonneg _))
  have h' := ((Equiv.prodComm Mode Mode).hasSum_iff.mpr h).add (inputs.hasSum_iff.mpr h)
  change HasSum _ (2 * s)
  rw [show 2 * s = (2:ℝ)⁻¹ * (s + s + (s + s)) by ring]
  apply ((h'.add (flipInputs.hasSum_iff.mpr h')).mul_left (2:ℝ)⁻¹).congr_fun
  rintro ⟨k,p⟩
  simp only [majorant, Function.comp_apply, Equiv.prodComm_apply, Prod.swap, inputs, flipInputs,
    Equiv.coe_fn_mk, sub_sub_cancel]
  ring

private lemma prod_le_majorant {F G : Mode → ℝ} (hf₀ : 0 ≤ F) (k p : Mode) :
    G k * (F p * G (k-p) + G p * F (k-p)) ≤ majorant F G (k,p) := by
  have h₁ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (G k) (G (k-p))) (hf₀ p)
  have h₂ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (G k) (G p)) (hf₀ (k-p))
  simp only [majorant]
  linarith

private lemma sq_summable {G : Mode → ℝ} (hg : Summable G) (hg₀ : 0 ≤ G) :
    Summable (fun i => G i^2) := by
  have h := hg.mul_of_nonneg hg hg₀ hg₀
  simpa [Function.comp_def,sq] using h.comp_injective (i := fun i => (i,i))
    (by intro i j h; exact congrArg Prod.fst h)

private lemma pair_sum {a b : Field} (k : Mode) (h : Summable (interaction a b k)) :
    HasSum (fun p => pair (b k) (interaction a b k p)) (pair (b k) (adv a b k)) :=
  Complex.hasSum_re (h.hasSum.mul_left (star (b k)))

private def weighted (m : ℕ) (a : Field) : Field := fun k => (weight m k : ℂ) * a k

private lemma scale_pair (m : ℕ) (a : Field) (k p : Mode) :
    pair (weighted m a k) (interaction a (weighted m a) k p) =
      weight m k * weight m (k-p) * pair (a k) (interaction a a k p) := by
  unfold weighted interaction pair
  rw [show star ((weight m k : ℂ) * a k) *
      (↑(coupling p (k-p)) * a p * (↑(weight m (k-p)) * a (k-p))) =
      ↑(weight m k * weight m (k-p)) *
      (star (a k) * (↑(coupling p (k-p)) * a p * a (k-p))) by
        rw [star_mul, Complex.ofReal_mul]
        simp only [Complex.star_def,Complex.conj_ofReal]
        ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma pair_bound (a : Field) (k p : Mode) :
    |pair (a k) (interaction a a k p)| ≤
      ‖a k‖ * (|coupling p (k-p)| * ‖a p‖ * ‖a (k-p)‖) := by
  unfold pair interaction
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma symbol_bound (m : ℕ) (k p : Mode) :
    |weight m k - weight m (k-p)| * |coupling p (k-p)| ≤
      coeff m * (weight 1 p * weight m (k-p) + weight m p * weight 1 (k-p)) := by
  have h₁ := radius_add_le p (k-p)
  rw [add_sub_cancel] at h₁
  have h₂ := radius_add_le k (-p)
  rw [radius_neg, ← sub_eq_add_neg] at h₂
  have h : |1 + radius k - (1 + radius (k-p))| ≤ 1 + radius p :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h' := pow_diff m (add_nonneg zero_le_one (radius_nonneg p))
    (add_nonneg zero_le_one (radius_nonneg (k-p))) (add_nonneg zero_le_one (radius_nonneg k)) h
  simp only [weight, pow_one]
  exact (mul_le_mul_of_nonneg_left ((abs_coupling_le p (k-p)).trans
    (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)).trans h'

private lemma weighted_rapid (m : ℕ) {a : Field} (ha : Rapid a) :
    Rapid (weighted m a) := by
  intro n
  refine (ha (n + m)).congr ?_
  intro k
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _),
    weight, pow_add, mul_assoc]

private def amp (a : Field) (m : ℕ) (k : Mode) : ℝ := weight m k * ‖a k‖

private lemma amp_nonneg (a : Field) (m : ℕ) : 0 ≤ amp a m :=
  fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _)

private lemma pointwise (m : ℕ) (a : Field) (k p : Mode) :
    |(weight m k)^2 * pair (a k) (interaction a a k p) -
      pair (weighted m a k) (interaction a (weighted m a) k p)| ≤
      coeff m * majorant (amp a 1) (amp a m) (k,p) := by
  rw [scale_pair, ← sub_mul, sq, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (weight_nonneg m k)]
  have h₁ := pair_bound a k p
  have hk := weight_nonneg m k
  have h₂ := symbol_bound m k p
  calc
    _ ≤ weight m k * |weight m k - weight m (k-p)| *
        (‖a k‖ * (|coupling p (k-p)| * ‖a p‖ * ‖a (k-p)‖)) := by gcongr
    _ = (|weight m k - weight m (k-p)| * |coupling p (k-p)|) *
        (weight m k * ‖a k‖ * ‖a p‖ * ‖a (k-p)‖) := by ring
    _ ≤ (coeff m * (weight 1 p * weight m (k-p) + weight m p * weight 1 (k-p))) *
        (weight m k * ‖a k‖ * ‖a p‖ * ‖a (k-p)‖) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = coeff m * (amp a m k *
        (amp a 1 p * amp a m (k-p) + amp a m p * amp a 1 (k-p))) := by unfold amp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (prod_le_majorant (amp_nonneg a 1) k p)
      (coeff_pos m).le

private lemma raw_summable (m : ℕ) {a : Field} (ha : Rapid a) :
    Summable (fun k => |weight m k ^ 2| * ‖a k‖) := by
  refine (ha (m + m)).congr ?_
  intro k
  rw [abs_of_nonneg (sq_nonneg _), weight, sq, pow_add]

private lemma bound_sum (m : ℕ) {a : Field} (ha : Rapid a) :
    HasSum (fun v => coeff m * majorant (amp a 1) (amp a m) v)
      ((2 * coeff m) * (∑' k, weight 1 k * ‖a k‖) * sob m a) := by
  have hg : Summable (fun k => amp a m k ^ 2) :=
    sq_summable (ha.summable_weight m) (amp_nonneg a m)
  have h := (majorant_sum (ha.summable_weight 1) (amp_nonneg a 1) hg).mul_left (coeff m)
  have hs : (∑' i, amp a m i ^ 2) = sob m a := by
    unfold sob energy amp
    simp only [mul_pow]
  rw [hs] at h
  rwa [show (2 * coeff m) * (∑' k, weight 1 k * ‖a k‖) * sob m a =
    coeff m * (2 * ((∑' i, weight 1 i * ‖a i‖) * sob m a)) by ring]

private lemma abs_sum_le {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (h : ∀ i, |f i| ≤ g i) : |x| ≤ y :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

end Commutator

open Commutator

/-- The constant at positive order m is m · 2^m. It is independent of the
size of the support and of the dissipation parameters. -/
theorem sob_commutator_bound (m : ℕ) {a : Field} (ha : Rapid a) (hra : RealMeanZero a) :
    |∑' k, (weight m k)^2 * pair (a k) (adv a a k)| ≤
      (2 * coeff m) * (∑' k, weight 1 k * ‖a k‖) * sob m a := by
  have hb := weighted_rapid m ha
  -- Verify absolute convergence before subtracting the skew term.
  have h₁ := summable_weighted_pair_adv (w := fun k => weight m k ^ 2) (c := a)
    ha ha (raw_summable m ha)
  have h₂ := summable_pair_adv ha hb hb
  have hu := bound_sum m ha
  have hsum := hu.prod_fiberwise (fun k => (hu.summable.prod_factor k).hasSum)
  conv_lhs =>
    arg 1
    rw [← sub_zero (∑' k, (weight m k)^2 * pair (a k) (adv a a k)),
      ← adv_cancel ha hb hra]
  -- First sum the pointwise bound in p, then in k.
  refine abs_sum_le (h₁.hasSum.sub h₂.hasSum) hsum ?_
  intro k
  have hx := (pair_sum k (ha.summable_interaction ha k)).mul_left (weight m k ^ 2)
  have hy := pair_sum k (ha.summable_interaction hb k)
  exact abs_sum_le (hx.sub hy) (hu.summable.prod_factor k).hasSum (pointwise m a k)

/-- The two-sided estimate with a positive order-dependent constant. -/
theorem sob_commutator_abs (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ a : Field, Rapid a → RealMeanZero a →
    |∑' k, (weight m k)^2 * pair (a k) (adv a a k)| ≤
      C * (∑' k, weight 1 k * ‖a k‖) * sob m a :=
  ⟨2 * coeff m, mul_pos (by norm_num) (coeff_pos m),
    fun _ ha hra => sob_commutator_bound m ha hra⟩

/-- Tame upper bound for the nonlinear contribution to the Sobolev energy. -/
theorem sob_commutator (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ a : Field, Rapid a → RealMeanZero a →
    (∑' k, (weight m k)^2 * pair (a k) (adv a a k)) ≤
      C * (∑' k, weight 1 k * ‖a k‖) * sob m a := by
  obtain ⟨C, hC, h⟩ := sob_commutator_abs m
  exact ⟨C, hC, fun a ha hra => (le_abs_self _).trans (h a ha hra)⟩

end DSQG
