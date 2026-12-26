/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE
public import Sqg.GalerkinBounds
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Positive-time smoothing with constants uniform in the box

The dissipative term is retained in each high-order energy identity. Multiplying
the energy of order m+3 by t^(q+1), with βq ≥ 2m, removes its initial value
and gives a bound from the order-three energy alone. This step requires
positive viscosity.
-/

@[expose] public section
noncomputable section
open Set

namespace DSQG
namespace GalerkinLimit
open GalerkinBounds GalerkinODE

variable {β ν S M t L : ℝ} {a : Field} {n q m : ℕ} {f : History}

/-- Dissipative tame estimate before discarding any damping. -/
theorem differential_loss (hg : Galerkin β ν a n f S) (m : ℕ) (ht : t ∈ Icc 0 S) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => sob m (f s)) d (Icc 0 S) t ∧
      d + 2 * ν * sobLoss β m (f t) ≤ rate m * Real.sqrt (sob 3 (f t)) * sob m (f t) := by
  let D (k : Mode) := weight m k ^ 2 * (2 * inner ℝ (f t k) (rhs β ν (f t) k))
  have hD : ∀ k ∈ box n, HasDerivWithinAt (fun s => weight m k ^ 2 * ‖f s k‖ ^ 2)
      (D k) (Icc 0 S) t := by
    intro k hk
    simpa only [D, cut, ite_eq_left (mem_box.mp hk)] using
      ((hg.ode t ht k).norm_sq.const_mul (weight m k ^ 2))
  have hs := hg.support t ht
  have hr : Rapid (f t) := hs ▸ rapid_cut n (f t)
  refine ⟨∑ k ∈ box n, D k, ?_, ?_⟩
  · have hd := HasDerivWithinAt.fun_sum
      (A := fun k s => weight m k ^ 2 * ‖f s k‖ ^ 2) hD
    exact hd.congr (fun s h => energy_box (hg.support s h) _) (energy_box hs _)
  · have he : (∑ k ∈ box n, D k) + 2 * ν * sobLoss β m (f t) =
        2 * ∑' k, weight m k ^ 2 * pair (f t k) (adv (f t) (f t) k) := by
      rw [sobLoss, energy_box hs, tsum_eq_sum (s := box n) (by
        intro k hk
        simp [pair, outside_zero hs hk]), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      unfold D
      rw [inner_rhs]
      ring
    rw [he]
    have hc := (le_abs_self _).trans (sob_commutator_bound m hr (hg.reality t ht))
    have hgrad := gradient_le_three hr
    calc
      _ ≤ 2 * ((2 * Commutator.coeff m) *
          (∑' k, weight 1 k * ‖f t k‖) * sob m (f t)) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
      _ ≤ 2 * ((2 * Commutator.coeff m) *
          (Real.sqrt latticeConstant * Real.sqrt (sob 3 (f t))) * sob m (f t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgrad
              (mul_nonneg (by norm_num) (Commutator.coeff_pos m).le))
            (sob_nonneg _ _)) (by norm_num)
      _ = _ := by unfold rate; ring

private theorem low_weight {r C : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 1)
    (hq : ((m*2 : ℕ) : ℝ) ≤ β * q) (h : t * r ^ β ≤ C) :
    t^q * ((1+r)^m)^2 ≤ 2^(m*2) * (1 + C^q) := by
  have hC : 0 ≤ C := (mul_nonneg ht.1 (Real.rpow_nonneg hr β)).trans h
  rw [← pow_mul]
  rcases le_total r 1 with hl | hl
  · have hr' : 1 + r ≤ 2 := by linarith only [hl]
    refine le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1 ht.2)) ?_
    exact (pow_le_pow_left₀ (by positivity) hr' _).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hC q)))
  · have he : r^(m*2) ≤ (r^β)^q := by
      rw [← Real.rpow_natCast r, ← Real.rpow_mul_natCast hr]
      exact Real.rpow_le_rpow_of_exponent_le hl hq
    have hr' : 1 + r ≤ 2*r := by linarith only [hl]
    calc
      _ ≤ t^q * (2*r)^(m*2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' _) (pow_nonneg ht.1 _)
      _ = 2^(m*2) * (t^q * r^(m*2)) := by rw [mul_pow]; ring
      _ ≤ 2^(m*2) * (t^q * (r^β)^q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (pow_nonneg ht.1 _)) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (mul_nonneg ht.1 (Real.rpow_nonneg hr _)) h _).trans
            (le_add_of_nonneg_left zero_le_one)) (by positivity)

/-- Explicit constant for the order gain from the low part of the spectrum. -/
def smoothingCost (m q : ℕ) (L ν : ℝ) : ℝ :=
  L * (2^(m*2) * (1 + (L / (2*ν))^q))

private theorem mode_loss (hn : 0 < ν) (hL : 0 ≤ L) (ht : t ∈ Icc 0 1)
    (hq : ((m*2 : ℕ) : ℝ) ≤ β * q) (k : Mode) :
    L * t^q * weight m k ^ 2 ≤
      2 * ν * t^(q+1) * (weight m k ^ 2 * radius k ^ β) + smoothingCost m q L ν := by
  have hr := radius_nonneg k
  rcases le_total (t * radius k ^ β) (L / (2*ν)) with h | h
  · apply le_add_of_nonneg_of_le
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _))
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr _)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (low_weight hr ht hq h) hL
  · apply le_add_of_le_of_nonneg _ (by unfold smoothingCost; positivity)
    have h' : L ≤ t * radius k ^ β * (2*ν) := (div_le_iff₀ (by positivity)).mp h
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (pow_nonneg ht.1 _)) (sq_nonneg _)).trans_eq
        (by rw [pow_succ]; ring)

private theorem weighted_loss (ha : cut n a = a) (hn : 0 < ν)
    (hL : 0 ≤ L) (ht : t ∈ Icc 0 1)
    (hq : ((m*2 : ℕ) : ℝ) ≤ β * q) :
    L * t^q * sob (m+3) a ≤
      2 * ν * t^(q+1) * sobLoss β (m+3) a + smoothingCost m q L ν * sob 3 a := by
  rw [sob, sob, sobLoss, energy_box ha, energy_box ha, energy_box ha,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro k _
  have h := mul_le_mul_of_nonneg_right (mode_loss hn hL ht hq k)
    (mul_nonneg (sq_nonneg (weight 3 k)) (sq_nonneg ‖a k‖))
  rw [show weight (m+3) k = weight m k * weight 3 k from pow_add _ _ _]
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

private theorem combine_loss {K C E D d e : ℝ}
    (ht : t ∈ Icc 0 1) (he : 0 ≤ E) (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : e ≤ M)
    (hd : d + 2*ν*D ≤ K*E)
    (hw : (((q+1 : ℕ) : ℝ) + K) * t^q * E ≤ 2*ν*t^(q+1)*D + C*e) :
    ((q+1 : ℕ) : ℝ) * t^q * E + t^(q+1) * d - C*M ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left hd (pow_nonneg ht.1 (q+1))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK ht.2)
    (mul_nonneg (pow_nonneg ht.1 q) he)
  have h₃ := mul_le_mul_of_nonneg_left hM hC
  rw [pow_succ] at h₁ hw ⊢
  linarith only [h₁, h₂, h₃, hw]

/-- An order-three bound implies an explicit higher-energy estimate after
positive time, independent of both the initial high frequencies and box size. -/
theorem smoothing (hg : Galerkin β ν a n f S) (hn : 0 < ν) (hS : S ≤ 1)
    (hM : ∀ t ∈ Icc 0 S, sob 3 (f t) ≤ M)
    (hq : ((m*2 : ℕ) : ℝ) ≤ β * q) (ht : t ∈ Ioc 0 S) :
    t^q * sob (m+3) (f t) ≤
      smoothingCost m q (((q+1 : ℕ) : ℝ) + rate (m+3) * Real.sqrt M) ν * M := by
  let K := rate (m+3) * Real.sqrt M
  let L := ((q+1 : ℕ) : ℝ) + K
  let C := smoothingCost m q L ν
  let Y (s : ℝ) := s^(q+1) * sob (m+3) (f s) - C*M*s
  have hK : 0 ≤ K := mul_nonneg (rate_pos _).le (Real.sqrt_nonneg _)
  have hL : 0 ≤ L := add_nonneg (by positivity) hK
  have hC : 0 ≤ C := by unfold C smoothingCost; positivity
  have hd : ∀ s ∈ Icc 0 S, ∃ d, HasDerivWithinAt Y d (Icc 0 S) s ∧ d ≤ 0 := by
    intro s hs
    have hs' : s ∈ Icc 0 1 := ⟨hs.1, hs.2.trans hS⟩
    obtain ⟨d, hD, hd⟩ := differential_loss hg (m+3) hs
    have hh : d + 2*ν*sobLoss β (m+3) (f s) ≤ K * sob (m+3) (f s) := by
      exact hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM s hs)) (rate_pos _).le)
        (sob_nonneg _ _))
    have hl : HasDerivWithinAt (fun r => C*M*r) (C*M) (Icc 0 S) s := by
      simpa only [mul_one, id_eq] using (hasDerivWithinAt_id s (Icc 0 S)).const_mul (C*M)
    refine ⟨_, ((hasDerivWithinAt_pow (q+1) s).mul hD).sub hl, ?_⟩
    exact combine_loss hs' (sob_nonneg _ _) hK hC (hM s hs) hh
      (weighted_loss (hg.support s hs) hn hL hs' hq)
  have hanti : AntitoneOn Y (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hd s hs).choose_spec.1.continuousWithinAt
    · exact fun s hs =>
        ((hd s (interior_subset hs)).choose_spec.1.mono interior_subset).differentiableWithinAt
    · intro s hs
      obtain ⟨d, h, hp⟩ := hd s (interior_subset hs)
      rw [(h.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
      exact hp
  have h := hanti (left_mem_Icc.mpr hg.pos.le) ⟨ht.1.le, ht.2⟩ ht.1.le
  have hz : Y 0 = 0 := by simp [Y]
  rw [hz] at h
  apply (mul_le_mul_iff_left₀ ht.1).mp
  exact le_trans (le_of_eq (show t^q * sob (m+3) (f t) * t =
    t^(q+1) * sob (m+3) (f t) by rw [pow_succ]; ring)) (sub_nonpos.mp h)

/-- A single cap for the order-three energy throughout the interval gives a
box-independent cap at its positive right endpoint in every Sobolev order. -/
theorem smoothing_at (hb : 0 < β) (hn : 0 < ν) (hs : 0 < S) (hS : S ≤ 1)
    (M : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ {n : ℕ} {a : Field} {f : History}, Galerkin β ν a n f S →
      (∀ t ∈ Icc 0 S, sob 3 (f t) ≤ M) → sob m (f S) ≤ C := by
  obtain ⟨q, hq⟩ := exists_nat_gt (((m*2 : ℕ) : ℝ) / β)
  have hq' : ((m*2 : ℕ) : ℝ) ≤ β * q := ((div_lt_iff₀ hb).mp hq).le.trans_eq (mul_comm _ _)
  refine ⟨smoothingCost m q (((q+1 : ℕ) : ℝ) + rate (m+3) * Real.sqrt M) ν * M / S^q, ?_⟩
  intro n a f hg hM
  have hr : Rapid (f S) := (hg.support S ⟨hs.le, le_rfl⟩) ▸ rapid_cut n (f S)
  refine (sob_mono hr (Nat.le_add_right m 3)).trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact smoothing hg hn hS hM hq' ⟨hs, le_rfl⟩

end GalerkinLimit
end DSQG
