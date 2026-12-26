/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Spectrum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Geometry and summability for the periodic SQG symbol -/

@[expose] public section
noncomputable section
namespace DSQG

theorem radius_nonneg (k : Mode) : 0 ≤ radius k := Real.sqrt_nonneg _

@[simp] theorem radius_zero : radius 0 = 0 := by simp [radius]

@[simp] theorem radius_neg (k : Mode) : radius (-k) = radius k := by
  simp [radius]

theorem radius_sq (k : Mode) : radius k ^ 2 = (k.1 : ℝ)^2 + (k.2 : ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem abs_fst_le_radius (k : Mode) : |(k.1 : ℝ)| ≤ radius k :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem abs_snd_le_radius (k : Mode) : |(k.2 : ℝ)| ≤ radius k :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

theorem one_le_radius {k : Mode} (hk : k ≠ 0) : 1 ≤ radius k := by
  by_cases h : k.1 = 0
  · have hn : k.2 ≠ 0 := fun h' => hk (Prod.ext h h')
    exact le_trans (by exact_mod_cast Int.one_le_abs hn) (abs_snd_le_radius k)
  · exact le_trans (by exact_mod_cast Int.one_le_abs h) (abs_fst_le_radius k)

theorem radius_add_le (p q : Mode) : radius (p + q) ≤ radius p + radius q := by
  have hdot : (p.1 : ℝ) * q.1 + (p.2 : ℝ) * q.2 ≤ radius p * radius q := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (radius_nonneg p) (radius_nonneg q))
    rw [mul_pow, radius_sq, radius_sq]
    linarith only [sq_nonneg ((p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1)]
  refine le_of_sq_le_sq ?_ (add_nonneg (radius_nonneg p) (radius_nonneg q))
  rw [radius_sq, add_sq (radius p), radius_sq, radius_sq]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  linarith only [hdot]

theorem abs_wedge_le (p q : Mode) : |wedge p q| ≤ radius p * radius q := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (radius_nonneg p) (radius_nonneg q))
  rw [mul_pow, radius_sq, radius_sq, wedge]
  linarith only [sq_nonneg ((p.1 : ℝ) * q.1 + (p.2 : ℝ) * q.2)]

theorem abs_coupling_le (p q : Mode) : |coupling p q| ≤ radius q := by
  by_cases hp : p = 0
  · simp [hp, coupling, radius_nonneg]
  rw [coupling, abs_div, abs_of_nonneg (radius_nonneg p)]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_radius hp))).2
  rw [mul_comm]
  exact abs_wedge_le p q

theorem one_le_weight (m : ℕ) (k : Mode) : 1 ≤ weight m k :=
  one_le_pow₀ (le_add_of_nonneg_right (radius_nonneg k))

theorem weight_nonneg (m : ℕ) (k : Mode) : 0 ≤ weight m k :=
  zero_le_one.trans (one_le_weight m k)

theorem weight_add_le (m : ℕ) (p q : Mode) :
    weight m (p + q) ≤ weight m p * weight m q := by
  unfold weight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg _))
  linarith only [radius_add_le p q, mul_nonneg (radius_nonneg p) (radius_nonneg q)]

private theorem summable_inv_quadratic :
    Summable (fun n : ℤ => ((1 + |(n : ℝ)|)^2)⁻¹) := by
  have hp := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  apply Summable.of_nat_of_neg <;>
    simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      (fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)), add_comm] using hp

theorem summable_inv_weight : Summable (fun k : Mode => (weight 4 k)⁻¹) := by
  have h := summable_inv_quadratic
  have hn : 0 ≤ (fun n : ℤ => ((1 + |(n : ℝ)|)^2)⁻¹) := fun n => by
    change 0 ≤ ((1 + |(n : ℝ)|)^2)⁻¹
    positivity
  refine Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (weight_nonneg _ k))
    (fun k => ?_) (h.mul_of_nonneg h hn hn)
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ (1 + radius k)^2 * (1 + radius k)^2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (abs_fst_le_radius k) 1) 2)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (abs_snd_le_radius k) 1) 2)
        (sq_nonneg _) (sq_nonneg _)
    _ = weight 4 k := by unfold weight; ring

theorem UniformRapid.atTime {f : History} {S : ℝ} (hf : UniformRapid f S) {t : ℝ}
    (ht : t ∈ Set.Icc 0 S) : Rapid (f t) := by
  intro m
  obtain ⟨b, hb, h⟩ := hf m
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (h t ht) hb

theorem Rapid.summable_norm {a : Field} (ha : Rapid a) : Summable (fun k => ‖a k‖) := by
  simpa using ha 0

theorem Rapid.summable_weight {a : Field} (ha : Rapid a) (m : ℕ) :
    Summable (fun k => weight m k * ‖a k‖) := ha m

theorem Rapid.summable_radius {a : Field} (ha : Rapid a) :
    Summable (fun k => radius k * ‖a k‖) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (radius_nonneg k) (norm_nonneg _))
    (fun k => ?_) (ha 1)
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

theorem norm_interaction_le (a b : Field) (k p : Mode) :
    ‖interaction a b k p‖ ≤ ‖a p‖ * (radius (k - p) * ‖b (k - p)‖) := by
  rw [interaction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm _ ‖a p‖,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_coupling_le _ _) (norm_nonneg _)) (norm_nonneg _)

theorem Rapid.summable_interaction {a b : Field} (ha : Rapid a) (hb : Rapid b) (k : Mode) :
    Summable (interaction a b k) := by
  have h := ha.summable_norm.mul_of_nonneg hb.summable_radius (fun _ => norm_nonneg _)
    (fun i => mul_nonneg (radius_nonneg i) (norm_nonneg _))
  have hi : Function.Injective (fun p : Mode => (p, k - p)) :=
    fun _ _ he => congrArg Prod.fst he
  exact (h.comp_injective hi).of_norm_bounded (norm_interaction_le a b k)

theorem rapid_cut (n : ℕ) (a : Field) : Rapid (cut n a) := by
  intro m
  let s := Finset.Icc (-(n : ℤ)) (n : ℤ)
  refine summable_of_ne_finset_zero (s := s ×ˢ s) ?_
  intro k hk
  have h : ¬inBox n k := by
    simpa only [inBox, abs_le, Finset.mem_product, s, Finset.mem_Icc] using hk
  simp [cut, h]

end DSQG
