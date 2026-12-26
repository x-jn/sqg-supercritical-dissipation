/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Forcing

/-!
# A uniform residual estimate for a fixed spatial comparison

The Hamiltonian norm of the SQG right hand side is controlled by order-one
Sobolev energy. The bound below uses the output frequency in the multiplier
and a summable cubic majorant on the two-dimensional lattice.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Rayleigh

variable {a b : Field} {β ν : ℝ}

def cubic (k : Mode) : ℝ := ((1 + radius k)^3)⁻¹

def latticeCost : ℝ := ∑' k, cubic k

theorem cubic_nonneg (k : Mode) : 0 ≤ cubic k :=
  inv_nonneg.mpr (weight_nonneg 3 k)

theorem latticeCost_nonneg : 0 ≤ latticeCost := tsum_nonneg cubic_nonneg

private theorem cubic_sum : HasSum cubic latticeCost := by
  let g := fun n : ℤ => ((1 + |(n:ℝ)|) ^ (3/2:ℝ))⁻¹
  have hs : Summable g := by
    have hp := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2))
    apply Summable.of_nat_of_neg <;>
      simpa only [g, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
        (fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)), add_comm] using hp
  have hg : 0 ≤ g := fun n => by simp only [g]; positivity
  refine Summable.hasSum (Summable.of_nonneg_of_le cubic_nonneg ?_
    (hs.mul_of_nonneg hs hg hg))
  intro k
  simp only [g, cubic, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have h (x : ℝ) (hx : |x| ≤ radius k) :=
    Real.rpow_le_rpow (show 0 ≤ 1 + |x| by positivity)
      (add_le_add_right hx 1) (by norm_num : (0:ℝ) ≤ 3/2)
  have hr : 0 < 1 + radius k := add_pos_of_pos_of_nonneg one_pos (radius_nonneg _)
  refine (mul_le_mul (h _ (abs_fst_le_radius k)) (h _ (abs_snd_le_radius k))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hr, show (3/2:ℝ)+3/2 = 3 by norm_num, Real.rpow_ofNat]

private theorem cubic_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    x+y ≤ 2 * ((x^3)⁻¹ + (y^3)⁻¹) * (x^2 * y^2) := by
  calc
    _ ≤ 2 * y := by linarith only [h]
    _ ≤ 2 * (x^3)⁻¹ * (x^2 * y^2) := by
      field_simp
      exact h
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by norm_num)) (by positivity)

private theorem geom (k p : Mode) :
    radius k ≤ 2 * (cubic p + cubic (k-p)) * (weight 1 p ^ 2 * weight 1 (k-p) ^ 2) := by
  have hx : 0 < 1 + radius p := add_pos_of_pos_of_nonneg one_pos (radius_nonneg _)
  have hy : 0 < 1 + radius (k-p) := add_pos_of_pos_of_nonneg one_pos (radius_nonneg _)
  have hk : radius k ≤ radius p + radius (k-p) := by
    simpa only [add_sub_cancel] using radius_add_le p (k-p)
  simp only [weight, pow_one, cubic]
  rcases le_total (1+radius p) (1+radius (k-p)) with h|h
  · exact (show radius k ≤ 1+radius p+(1+radius (k-p)) by linarith only [hk]).trans
      (cubic_aux hx hy h)
  · linarith only [hk, cubic_aux hy hx h]

private def E (a : Field) (k : Mode) : ℝ := weight 1 k ^ 2 * ‖a k‖^2

private theorem E_pos (a : Field) : 0 ≤ E a :=
  fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem output_dom (a : Field) (k p : Mode) :
    ‖interaction a a k p‖ ≤
      Real.sqrt (radius k * (2 * (cubic p + cubic (k-p)))) *
        Real.sqrt (E a p * E a (k-p)) := by
  have hr := radius_nonneg k
  have hp := cubic_nonneg p
  have hq := cubic_nonneg (k-p)
  have he := E_pos a p
  have he' := E_pos a (k-p)
  have hbound : |coupling p (k-p)| ≤ radius k := by
    simpa only [add_sub_cancel] using coupling_output p (k-p)
  rw [interaction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound
    (norm_nonneg _)) (norm_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg he he')]
  unfold E
  have h := mul_le_mul_of_nonneg_left (geom k p)
    (show 0 ≤ radius k * ‖a p‖^2 * ‖a (k-p)‖^2 by positivity)
  linarith only [h]

def splitFreq : Mode × Mode ≃ Mode × Mode where
  toFun kp := (kp.2, kp.1 - kp.2)
  invFun pq := (pq.1 + pq.2, pq.1)
  left_inv kp := by simp
  right_inv pq := by simp

private theorem conv (ha : Rapid a) :
    HasSum (fun k => ∑' p, E a p * E a (k-p)) (sob 1 a ^ 2) ∧
      ∀ k, Summable (fun p => E a p * E a (k-p)) := by
  have h : HasSum (E a) (sob 1 a) :=
    (ha.energy_series (w:=fun k => weight 1 k ^ 2) (weight_square 1)).hasSum
  have hs := h.summable.mul_of_nonneg h.summable (E_pos a) (E_pos a)
  have ht : HasSum (fun z : Mode × Mode => E a z.1 * E a z.2) (sob 1 a ^ 2) := by
    rw [sq]
    exact h.mul h hs
  have hv : HasSum (fun kp : Mode × Mode => E a kp.2 * E a (kp.1-kp.2)) (sob 1 a ^ 2) :=
    splitFreq.hasSum_iff.mpr ht
  exact ⟨hv.prod_fiberwise (fun k => (hv.summable.prod_factor k).hasSum),fun k => hv.summable.prod_factor k⟩

private theorem output_sq (ha : Rapid a) (k : Mode) :
    ‖adv a a k‖^2 ≤ radius k * (4*latticeCost) * (∑' p, E a p * E a (k-p)) := by
  have hs := (conv ha).2 k
  have hnn (p : Mode) := mul_nonneg (E_pos a p) (E_pos a (k-p))
  have hr := radius_nonneg k
  have hl := latticeCost_nonneg
  have h' : HasSum (fun p => cubic (k-p)) latticeCost :=
    (Equiv.subLeft k).hasSum_iff.mpr cubic_sum
  have hleft := ((cubic_sum.add h').mul_left 2).mul_left (radius k)
  have hn (p : Mode) := mul_nonneg hr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (add_nonneg (cubic_nonneg p) (cubic_nonneg (k-p))))
  have hu : ‖adv a a k‖ ≤ Real.sqrt (radius k * (4*latticeCost)) *
      Real.sqrt (∑' p, E a p * E a (k-p)) := by
    refine le_of_tendsto (ha.summable_interaction ha k).hasSum.norm ?_
    refine Filter.Eventually.of_forall ?_
    intro s
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p _ => output_dom a k p)).trans
      ((Real.sum_sqrt_mul_sqrt_le s hn hnn).trans ?_))
    have hsum := hleft.summable.sum_le_tsum s (fun p _ => hn p)
    rw [hleft.tsum_eq, show (2:ℝ) * (latticeCost + latticeCost) = 4*latticeCost by ring] at hsum
    exact mul_le_mul (Real.sqrt_le_sqrt hsum)
      (Real.sqrt_le_sqrt (hs.sum_le_tsum s (fun p _ => hnn p))) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (tsum_nonneg hnn)]

theorem adv_ham_bound (ha : Datum a) :
    ham (adv a a) ≤ 4 * latticeCost * sob 1 a ^ 2 := by
  refine hasSum_le ?_ (ham_sum (datum_adv ha ha).2) ((conv ha.2).1.mul_left (4*latticeCost))
  intro k
  have hpos : 0 ≤ 4 * latticeCost * (∑' p, E a p * E a (k-p)) :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) latticeCost_nonneg)
      (tsum_nonneg (fun p => mul_nonneg (E_pos a p) (E_pos a (k-p))))
  refine (mul_le_mul_of_nonneg_left (output_sq ha.2 k)
    (inv_nonneg.mpr (radius_nonneg _))).trans ?_
  rw [mul_assoc (radius k), ← mul_assoc]
  refine mul_le_of_le_one_left hpos ?_
  by_cases hr : radius k = 0
  · simp [hr]
  rw [inv_mul_cancel₀ hr]

end DSQG.Cascade.Quotient
