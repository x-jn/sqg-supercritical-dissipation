/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Commutator
public import Sqg.Moments
import Mathlib.Tactic.GCongr

/-!
# Linearized SQG about an arbitrary background

Only the background enters the growth rate. In particular a large first-shell
solution incurs one factor of its amplitude and no derivative of the
perturbation above the order of the energy.
-/

@[expose] public section
noncomputable section

namespace DSQG
namespace Linearized

private def W (m : ℕ) (a : Field) : Field := fun k => (weight m k : ℂ) * a k

private lemma rapid_W (m : ℕ) {a : Field} (ha : Rapid a) : Rapid (W m a) := by
  intro n
  refine (ha (n + m)).congr ?_
  intro k
  rw [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _),
    weight, pow_add, mul_assoc]

private lemma weight_diff (m : ℕ) (k p : Mode) :
    |weight m k - weight m (k-p)| * radius (k-p) ≤
      (m : ℝ) * (weight m p * weight m (k-p)) := by
  let x := 1 + radius p
  let y := 1 + radius (k-p)
  let z := 1 + radius k
  have hx : 0 ≤ x := add_nonneg zero_le_one (radius_nonneg _)
  have hy : 0 ≤ y := add_nonneg zero_le_one (radius_nonneg _)
  have hz : 0 ≤ z := add_nonneg zero_le_one (radius_nonneg _)
  have ht := radius_add_le p (k-p)
  rw [add_sub_cancel] at ht
  have hu := radius_add_le k (-p)
  rw [radius_neg, ← sub_eq_add_neg] at hu
  have hd : |z - y| ≤ x := by
    unfold z y x
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hm : max z y ≤ x * y := by
    unfold z y x
    apply max_le
    · linarith only [ht, mul_nonneg (radius_nonneg p) (radius_nonneg (k-p))]
    · linarith only [radius_nonneg p, mul_nonneg (radius_nonneg p) (radius_nonneg (k-p))]
  change |z^m-y^m| * radius (k-p) ≤ (m:ℝ) * (x^m * y^m)
  cases m with
  | zero => simp
  | succ n =>
    have hm₀ : 0 ≤ max z y := le_trans hz (le_max_left _ _)
    have h := abs_pow_sub_pow_le z y (n+1)
    rw [Nat.add_sub_cancel, abs_of_nonneg hz, abs_of_nonneg hy] at h
    have hr : radius (k-p) ≤ y := le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ |z - y| * ↑(n+1) * (max z y)^n * radius (k-p) :=
        mul_le_mul_of_nonneg_right h (radius_nonneg _)
      _ ≤ x * ↑(n+1) * (x*y)^n * y := by
        have hr₀ := radius_nonneg (k-p)
        gcongr
      _ = _ := by rw [mul_pow, pow_succ x, pow_succ y]; ring

private lemma factor (a b : Field) (k p : Mode) (m : ℕ) :
    pair (W m b k) (interaction a (W m b) k p) =
      weight m k * weight m (k-p) * pair (b k) (interaction a b k p) := by
  unfold W interaction pair
  rw [show star ((weight m k : ℂ) * b k) *
      (↑(coupling p (k-p)) * a p * (↑(weight m (k-p)) * b (k-p))) =
      ↑(weight m k * weight m (k-p)) *
      (star (b k) * (↑(coupling p (k-p)) * a p * b (k-p))) by
        rw [star_mul, Complex.ofReal_mul]
        simp only [Complex.star_def, Complex.conj_ofReal]
        ring]
  simp

private lemma pair_est (a b : Field) (c : ℂ) (k p : Mode) :
    |pair c (interaction a b k p)| ≤ ‖c‖ * (‖a p‖ * (radius (k-p) * ‖b (k-p)‖)) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (norm_interaction_le a b k p) (norm_nonneg _)

private def A (a : Field) (m : ℕ) (p : Mode) : ℝ :=
  ((m : ℝ) + radius p) * weight m p * ‖a p‖

private def B (b : Field) (m : ℕ) (k : Mode) : ℝ := weight m k * ‖b k‖

private def dominate (m : ℕ) (a b : Field) (v : Mode × Mode) : ℝ :=
  (A a m v.2 * (B b m v.1)^2 + A a m v.2 * (B b m (v.1-v.2))^2) / 2

private lemma bound (m : ℕ) (a b : Field) (k p : Mode) :
    |weight m k ^ 2 * (pair (b k) (interaction a b k p) +
      pair (b k) (interaction b a k (k-p))) - pair (W m b k) (interaction a (W m b) k p)| ≤
      dominate m a b (k,p) := by
  have hk := weight_nonneg m k
  have hp := weight_nonneg m p
  have hq := weight_nonneg m (k-p)
  have hr := radius_nonneg p
  have h₁ : |weight m k ^ 2 * pair (b k) (interaction a b k p) -
      pair (W m b k) (interaction a (W m b) k p)| ≤
      (m:ℝ) * weight m p * ‖a p‖ * (B b m k * B b m (k-p)) := by
    rw [factor, ← sub_mul, sq, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hk]
    calc
      _ ≤ weight m k * |weight m k - weight m (k-p)| *
        (‖b k‖ * (‖a p‖ * (radius (k-p) * ‖b (k-p)‖))) :=
        mul_le_mul_of_nonneg_left (pair_est _ _ _ _ _) (by positivity)
      _ = (|weight m k - weight m (k-p)| * radius (k-p)) *
        (weight m k * ‖b k‖ * ‖a p‖ * ‖b (k-p)‖) := by ring
      _ ≤ ((m:ℝ) * (weight m p * weight m (k-p))) *
        (weight m k * ‖b k‖ * ‖a p‖ * ‖b (k-p)‖) :=
        mul_le_mul_of_nonneg_right (weight_diff m k p) (by positivity)
      _ = _ := by unfold B; ring
  have h₂ : |weight m k ^ 2 * pair (b k) (interaction b a k (k-p))| ≤
      radius p * weight m p * ‖a p‖ * (B b m k * B b m (k-p)) := by
    have he := pair_est b a (b k) k (k-p)
    rw [sub_sub_cancel] at he
    have hw := weight_add_le m p (k-p)
    rw [add_sub_cancel] at hw
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), sq]
    calc
      _ ≤ weight m k * (weight m p * weight m (k-p)) *
        (‖b k‖ * (‖b (k-p)‖ * (radius p * ‖a p‖))) := by gcongr
      _ = _ := by unfold B; ring
  rw [mul_add, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have ht := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (B b m k) (B b m (k-p)))
    (show 0 ≤ A a m p by unfold A; positivity)
  simp only [dominate]
  unfold A at *
  linarith only [ht]

private lemma sum_A (m : ℕ) {a : Field} (ha : Rapid a) : Summable (A a m) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((ha.summable_weight (m+1)).mul_left ((m:ℝ)+1))
  · have := radius_nonneg p
    have := weight_nonneg m p
    unfold A
    positivity
  · unfold A weight
    rw [pow_succ]
    have hr := radius_nonneg p
    have hw := weight_nonneg m p
    calc
      _ ≤ (((m:ℝ)+1) * (1 + radius p)) * (1 + radius p)^m * ‖a p‖ := by
        gcongr
        linarith only [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hr]
      _ = _ := by ring

private def reindex : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.2, v.1-v.2)
  invFun v := (v.1+v.2, v.1)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨p,q⟩; simp

private lemma sum_dominate (m : ℕ) {a b : Field} (ha : Rapid a) (hb : Rapid b) :
    HasSum (dominate m a b) ((∑' p, A a m p) * sob m b) := by
  have hf : Summable (A a m) := sum_A m ha
  have hf₀ : 0 ≤ A a m := fun p =>
    mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (radius_nonneg _))
      (weight_nonneg _ _)) (norm_nonneg _)
  have hg : Summable (B b m) := hb.summable_weight m
  have hg₀ : 0 ≤ B b m := fun k => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
  have hh : Summable (fun k => B b m k^2) := by
    simpa [Function.comp_def, sq] using
      (hg.mul_of_nonneg hg hg₀ hg₀).comp_injective (i := fun i => (i,i))
        (by intro i j h; exact congrArg Prod.fst h)
  have h₁ := hf.hasSum.mul hh.hasSum (hf.mul_of_nonneg hh hf₀ (fun i => sq_nonneg _))
  have h₂ := ((Equiv.prodComm Mode Mode).hasSum_iff.mpr h₁).add (reindex.hasSum_iff.mpr h₁)
  have hs : (∑' k, B b m k ^ 2) = sob m b := by
    simp only [B, sob, energy, mul_pow]
  have h₃ := h₂.mul_left (2:ℝ)⁻¹
  rw [hs, show ∀ x : ℝ, (2:ℝ)⁻¹ * (x + x) = x from fun x => by ring] at h₃
  apply h₃.congr_fun
  rintro ⟨k,p⟩
  simp only [dominate, Function.comp_apply, reindex, Equiv.prodComm_apply, Prod.swap,
    Equiv.coe_fn_mk]
  ring

private lemma sum_pair {a b : Field} (ha : Rapid a) (hb : Rapid b) (c : ℂ) (k : Mode) :
    HasSum (fun p => pair c (interaction a b k p)) (pair c (adv a b k)) :=
  Complex.hasSum_re ((ha.summable_interaction hb k).hasSum.mul_left (star c))

private lemma abs_sum_le {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (h : ∀ i, |f i| ≤ g i) : |x| ≤ y :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

private lemma pair_add (x y z : ℂ) : pair x (y+z) = pair x y + pair x z := by
  simp [pair, mul_add]

end Linearized

open Linearized

/-- The weighted energy growth rate of the linearization depends on the
background a and is independent of the shape and scales of b. -/
theorem sob_linearized_bound (m : ℕ) {a b : Field} (ha : Rapid a) (hra : RealMeanZero a)
    (hb : Rapid b) :
    |∑' k, (weight m k)^2 * pair (b k) (adv a b k + adv b a k)| ≤
      (∑' p, ((m : ℝ) + radius p) * weight m p * ‖a p‖) * sob m b := by
  have hw := rapid_W m hb
  have hf : Summable (fun k => |weight m k ^ 2| * ‖b k‖) := by
    refine (hb (m + m)).congr ?_
    intro k
    rw [abs_of_nonneg (sq_nonneg _), weight, sq, pow_add]
  have h₁ := summable_weighted_pair_adv (w := fun k => weight m k ^ 2) (c := b) ha hb hf
  have h₂ := summable_weighted_pair_adv (w := fun k => weight m k ^ 2) (c := b) hb ha hf
  have hx := summable_pair_adv ha hw hw
  have hu := sum_dominate m ha hb
  have hsum := hu.prod_fiberwise (fun k => (hu.summable.prod_factor k).hasSum)
  conv_lhs =>
    arg 1
    rw [← sub_zero (∑' k, (weight m k)^2 * pair (b k) (adv a b k + adv b a k)),
      ← adv_cancel ha hw hra]
  have hs : Summable (fun k => (weight m k)^2 * pair (b k) (adv a b k + adv b a k)) := by
    simp only [pair_add, mul_add]
    exact h₁.add h₂
  refine abs_sum_le (hs.hasSum.sub hx.hasSum) hsum ?_
  intro k
  rw [pair_add]
  have h₃ := (sum_pair ha hb (b k) k).add
    ((Equiv.subLeft k).hasSum_iff.mpr (sum_pair hb ha (b k) k))
  have h₄ := sum_pair ha hw (W m b k) k
  exact abs_sum_le ((h₃.mul_left (weight m k ^ 2)).sub h₄)
    (hu.summable.prod_factor k).hasSum (bound m a b k)

/-- A background supported on the first shell needs no high derivatives. -/
theorem sob_first_shell_linearized (m : ℕ) {a b : Field} (ha : Rapid a) (hra : RealMeanZero a)
    (hshell : ∀ k, a k ≠ 0 → radius k = 1) (hb : Rapid b) :
    |∑' k, (weight m k)^2 * pair (b k) (adv a b k + adv b a k)| ≤
      ((m:ℝ) + 1) * 2^m * (∑' p, ‖a p‖) * sob m b := by
  have hs : (∑' p, ((m : ℝ) + radius p) * weight m p * ‖a p‖) =
      ((m:ℝ)+1) * 2^m * (∑' p, ‖a p‖) := by
    rw [← ha.summable_norm.tsum_mul_left]
    refine tsum_congr ?_
    intro p
    by_cases h : a p = 0
    · simp [h]
    · simp only [weight, hshell p h, one_add_one_eq_two]
  rw [← hs]
  exact sob_linearized_bound m ha hra hb

/-- A scalar with all nonzero coefficients on the first shell induces no
self-advection. This also follows from the skew input exchange at one radius. -/
theorem adv_on_first_shell {a : Field} (ha : Rapid a) (hshell : ∀ k, a k ≠ 0 → radius k = 1) (k : Mode) :
    adv a a k = 0 := by
  have he : (interaction a a k) ∘ (Equiv.subLeft k) = fun p => - interaction a a k p := by
    funext p
    change interaction a a k (k-p) = -interaction a a k p
    unfold interaction
    rw [sub_sub_cancel]
    by_cases hp : a p = 0
    · simp [hp]
    by_cases hq : a (k-p) = 0
    · simp [hq]
    have hw : wedge (k-p) p = - wedge p (k-p) := by unfold wedge; ring
    rw [coupling, coupling, hw, hshell p hp, hshell (k-p) hq]
    simp only [div_one, Complex.ofReal_neg]
    ring
  have h := (ha.summable_interaction ha k).hasSum
  have h' := (Equiv.subLeft k).hasSum_iff.mpr h
  rw [he] at h'
  exact CharZero.eq_neg_self_iff.mp (h'.unique h.neg)

private lemma split_first_shell {a b : Field} (ha : Rapid a)
    (hshell : ∀ k, a k ≠ 0 → radius k = 1) (hb : Rapid b) (k : Mode) :
    adv (a+b) (a+b) k = (adv a b k + adv b a k) + adv b b k := by
  have haa := (ha.summable_interaction ha k).hasSum
  have hab := (ha.summable_interaction hb k).hasSum
  have hba := (hb.summable_interaction ha k).hasSum
  have hbb := (hb.summable_interaction hb k).hasSum
  have hs : HasSum (interaction (a+b) (a+b) k)
      (adv a a k + ((adv a b k + adv b a k) + adv b b k)) := by
    apply (haa.add ((hab.add hba).add hbb)).congr_fun
    intro p
    simp only [interaction, Pi.add_apply]
    ring
  rw [adv_on_first_shell ha hshell k, zero_add] at hs
  exact hs.tsum_eq

/-- A nonlinear perturbation of an unrestricted first-shell background.
The term linear in the background costs only its Fourier ℓ¹ norm. -/
theorem sob_first_shell_perturbation (m : ℕ) {a b : Field} (ha : Rapid a)
    (hra : RealMeanZero a) (hshell : ∀ k, a k ≠ 0 → radius k = 1)
    (hb : Rapid b) (hrb : RealMeanZero b) :
    |∑' k, (weight m k)^2 * pair (b k) (adv (a+b) (a+b) k)| ≤
      (((m:ℝ)+1) * 2^m * (∑' p, ‖a p‖) +
        2 * Commutator.coeff m * (∑' p, weight 1 p * ‖b p‖)) * sob m b := by
  have hf : Summable (fun k => |weight m k ^ 2| * ‖b k‖) := by
    refine (hb (m + m)).congr ?_
    intro k
    rw [abs_of_nonneg (sq_nonneg _), weight, sq, pow_add]
  have h₁ := summable_weighted_pair_adv (w := fun k => weight m k ^ 2) (c := b) ha hb hf
  have h₂ := summable_weighted_pair_adv (w := fun k => weight m k ^ 2) (c := b) hb ha hf
  have h₃ := summable_weighted_pair_adv (w := fun k => weight m k ^ 2) (c := b) hb hb hf
  have hs : Summable (fun k => (weight m k)^2 * pair (b k) (adv a b k + adv b a k)) := by
    simp only [pair_add, mul_add]
    exact h₁.add h₂
  have he (k : Mode) :
      (weight m k)^2 * pair (b k) (adv (a+b) (a+b) k) =
        (weight m k)^2 * pair (b k) (adv a b k + adv b a k) +
        (weight m k)^2 * pair (b k) (adv b b k) := by
    rw [split_first_shell ha hshell hb, pair_add, mul_add]
  rw [tsum_congr he, hs.tsum_add h₃, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (sob_first_shell_linearized m ha hra hshell hb)
    (sob_commutator_bound m hb hrb))

/-- Direct form for the derivative of the energy outside the first shell. -/
theorem sob_tail_transport (m : ℕ) {a : Field} (ha : Rapid a) (hra : RealMeanZero a) :
    |∑' k, (weight m k)^2 * pair (tailField a k) (adv a a k)| ≤
      (((m:ℝ)+1) * 2^m * (∑' p, ‖shell a p‖) +
        2 * Commutator.coeff m * (∑' p, weight 1 p * ‖tailField a p‖)) * sob m (tailField a) := by
  have hs : Rapid (shell a) := by
    intro n
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg n k) (norm_nonneg _))
      (fun k => ?_) (ha.summable_weight n)
    by_cases h : radius k = 1
    · simp [shell,h,weight]
    · simp [shell,h,mul_nonneg (weight_nonneg n k) (norm_nonneg _)]
  have ht : Rapid (tailField a) := by
    intro n
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg n k) (norm_nonneg _))
      (fun k => ?_) (ha.summable_weight n)
    by_cases h : radius k = 1
    · simp [tailField,h,mul_nonneg (weight_nonneg n k) (norm_nonneg _)]
    · simp [tailField,h,weight]
  have hrs : RealMeanZero (shell a) := by
    refine ⟨by simp [shell], fun k => ?_⟩
    by_cases h : radius k = 1 <;> simp [shell, h, hra.2]
  have hrt : RealMeanZero (tailField a) := by
    refine ⟨by simp [tailField, hra.1], fun k => ?_⟩
    by_cases h : radius k = 1 <;> simp [tailField, h, hra.2]
  have hsup : ∀ k, shell a k ≠ 0 → radius k = 1 := by
    intro k h
    by_contra hn
    simp [shell,hn] at h
  have he : shell a + tailField a = a := by
    funext k
    by_cases h : radius k = 1 <;> simp [shell, tailField, h]
  simpa only [he] using sob_first_shell_perturbation m hs hrs hsup ht hrt

end DSQG
