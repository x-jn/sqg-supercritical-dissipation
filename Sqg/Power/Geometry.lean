/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Defs
public import Sqg.Cascade.Geometry
import Mathlib.Tactic.FieldSimp

/-!
# Symmetric transfer for real powers

For either radial weight, the product of radius and weight is nondecreasing.
Across a pair of comparable positive radii its ratio is at most the fifth
power of the ratio of the radii. This remains true across the cutoff. The
fifth-power chord then bounds the determinant uniformly in the exponent.
-/

@[expose] public section
noncomputable section
namespace DSQG.Power

open Cascade (low triad)

private lemma weightNonneg {β N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ}
    (hw : W = w β N ∨ W = v β N) (k : Mode) : 0 ≤ W k := by
  have h : 0 ≤ w β N k := Real.rpow_nonneg (le_min (radius_nonneg k) (zero_le_one.trans hN)) _
  rcases hw with rfl | rfl
  · exact h
  · exact div_nonneg h ((radius_nonneg k).trans (le_max_left _ _))

private lemma lowNonneg (N : ℝ) (k : Mode) : 0 ≤ low N k := by
  unfold low
  split
  · exact radius_nonneg k
  · exact le_rfl

private lemma vIdentity {N : ℝ} (hN : 1 ≤ N) (β : ℝ) (k : Mode) :
    v β N k * radius k = w β N k * min (radius k) N / N := by
  have hn := zero_lt_one.trans_le hN
  have hm : 0 < max (radius k) N := hn.trans_le (le_max_right _ _)
  rw [v, div_mul_eq_mul_div, div_eq_div_iff hm.ne' hn.ne',
    mul_assoc, mul_assoc, min_mul_max]

private lemma weightMono {β N : ℝ} (hu : β ≤ 1) (hN : 1 ≤ N) {W : Mode → ℝ}
    (hw : W = w β N ∨ W = v β N) {k p : Mode} (hpk : radius p ≤ radius k) :
    W p * radius p ≤ W k * radius k := by
  have h0 := le_min (radius_nonneg p) (zero_le_one.trans hN)
  have h := min_le_min_right N hpk
  have hl : w β N p ≤ w β N k := Real.rpow_le_rpow h0 h (by linarith only [hu])
  have hk := weightNonneg (β := β) hN (W := w β N) (Or.inl rfl) k
  rcases hw with rfl | rfl
  · exact mul_le_mul hl hpk (radius_nonneg p) hk
  · rw [vIdentity hN, vIdentity hN]
    exact div_le_div_of_nonneg_right (mul_le_mul hl h h0 hk) (zero_le_one.trans hN)

/-- The denominator in the second weight can only improve the ratio. -/
private lemma weightRatio {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N) {k p : Mode}
    (hs : 0 < radius p) (hsr : radius p ≤ radius k) :
    W k ≤ (radius k / radius p)^4 * W p := by
  let x := radius k / radius p
  have hx : 1 ≤ x := (one_le_div hs).mpr hsr
  have hn := zero_lt_one.trans_le hN
  have hp := le_min hs.le hn.le
  have hm : min (radius k) N ≤ x * min (radius p) N := by
    rcases le_total (radius p) N with h | h
    · rw [min_eq_left h, show x * radius p = radius k from div_mul_cancel₀ _ hs.ne']
      exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left hn.le hx)
  have he : x ^ (4-β) ≤ x^4 := by
    exact (Real.rpow_le_rpow_of_exponent_le hx
      (show 4-β ≤ (↑(4:ℕ) : ℝ) by norm_num; linarith only [hb])).trans_eq
        (Real.rpow_natCast x 4)
  have hw' : w β N k ≤ x^4 * w β N p := by
    unfold w
    refine (Real.rpow_le_rpow (le_min (radius_nonneg k) hn.le) hm
      (show 0 ≤ 4 - β by linarith only [hu])).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hx) hp]
    exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp _)
  rcases hw with rfl | rfl
  · exact hw'
  · rw [v, v, div_eq_mul_inv (w β N k), div_eq_mul_inv (w β N p), ← mul_assoc]
    exact mul_le_mul hw' (inv_anti₀ (hn.trans_le (le_max_right _ _)) (max_le_max_right N hsr))
      (inv_nonneg.mpr (hn.le.trans (le_max_right _ _)))
      ((Real.rpow_nonneg (le_min (radius_nonneg k) hn.le) _).trans hw')

private lemma weightSlope {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N) {k p q : Mode}
    (ht : 0 < radius q) (hts : radius q ≤ radius p)
    (hsr : radius p ≤ radius k) (hr : radius k ≤ radius p + radius q) :
    (W k * radius k - W p * radius p) * radius p ≤
      31 * radius q * (W p * radius p) := by
  let x := radius k / radius p
  have hs := ht.trans_le hts
  have hx : 1 ≤ x := (one_le_div hs).mpr hsr
  have hy : x ≤ 2 := (div_le_iff₀ hs).mpr (by linarith only [hr, hts])
  have he : x * radius p = radius k := div_mul_cancel₀ _ hs.ne'
  have hr' : W k * radius k ≤ x^5 * (W p * radius p) := by
    refine (mul_le_mul_of_nonneg_right (weightRatio hb hu hN hw hs hsr)
      (radius_nonneg _)).trans_eq ?_
    change (x^4 * W p) * radius k = _
    rw [← he]
    ring
  have hc : x^5 - 1 ≤ 31 * (x - 1) := by
    have h1 := sub_nonneg.mpr hx
    have h2 := sub_nonneg.mpr hy
    have h0 := zero_le_one.trans hx
    have h : 0 ≤ (2-x)*(x-1)*(x^3 + 3*x^2 + 7*x + 15) := by positivity
    linarith only [h]
  calc
    _ ≤ ((x^5 - 1) * radius p) * (W p * radius p) := by
        linarith only [mul_le_mul_of_nonneg_right hr' hs.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right hc hs.le, he, hr])
      (mul_nonneg (weightNonneg hN hw p) hs.le)

/-- Multiply the determinant by RST, then group the terms as two differences
of r W(r). This controls both weights by the same monotonicity argument. -/
private lemma determinantBound {R S T A B C : ℝ}
    (ht : 0 < T) (hts : T ≤ S) (hsr : S ≤ R) (hr : R ≤ S + T)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hcb : C * T ≤ B * S) (hba : B * S ≤ A * R)
    (hd : (A * R - B * S) * S ≤ 31 * T * (B * S)) :
    |A * (S⁻¹ - T⁻¹) + B * (T⁻¹ - R⁻¹) + C * (R⁻¹ - S⁻¹)| * (S * T)
      ≤ 32 * T * min A B := by
  have hs := ht.trans_le hts
  have hr0 := hs.trans_le hsr
  have he : (A * (S⁻¹ - T⁻¹) + B * (T⁻¹ - R⁻¹) + C * (R⁻¹ - S⁻¹)) * (R * (S * T))
       = (B * S - A * R) * (S - T) + (B * S - C * T) * (R - S) := by
    field_simp
    ring
  have ha : |(B * S - A * R) * (S - T)| ≤ 31 * T * (B * S) := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact (mul_le_mul_of_nonneg_left (sub_le_self S ht.le) (sub_nonneg.mpr hba)).trans hd
  have hh : |(B * S - C * T) * (R - S)| ≤ B * S * T := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hsr))]
    exact mul_le_mul (sub_le_self _ (mul_nonneg hc ht.le)) (by linarith only [hr])
      (sub_nonneg.mpr hsr) (mul_nonneg hb hs.le)
  have hm : B * S ≤ min A B * R := by
    rw [min_mul_of_nonneg _ _ hr0.le]
    exact le_min hba (mul_le_mul_of_nonneg_left hsr hb)
  apply le_of_mul_le_mul_right _ hr0
  calc
    _ = |(B * S - A * R) * (S - T) + (B * S - C * T) * (R - S)| := by
        rw [← he, abs_mul, abs_of_pos (mul_pos hr0 (mul_pos hs ht))]
        ring
    _ ≤ 31 * T * (B * S) + B * S * T := (abs_add_le _ _).trans (add_le_add ha hh)
    _ = 32 * T * (B * S) := by ring
    _ ≤ 32 * T * (min A B * R) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private lemma sortedTriad {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N)
    {k p q : Mode} (h : k + p + q = 0) (hts : radius q ≤ radius p) (hsr : radius p ≤ radius k) :
    |triad W k p q| ≤ 32 * low N q * min (W k) (W p) := by
  by_cases hlow : radius q ≤ N
  · rw [low, ite_eq_left hlow]
    have hwg := abs_wedge_le p q
    rcases eq_or_lt_of_le (radius_nonneg q) with ht | ht
    · rw [← ht, mul_zero] at hwg
      have hz : wedge p q = 0 := abs_nonpos_iff.mp hwg
      simp [triad, hz, ← ht]
    have hr : radius k ≤ radius p + radius q := by
      have he : k = -(p+q) := add_eq_zero_iff_eq_neg.mp (by rwa [← add_assoc])
      rw [he, radius_neg]
      exact radius_add_le p q
    have hd := determinantBound ht hts hsr hr (weightNonneg hN hw p) (weightNonneg hN hw q)
      (weightMono hu hN hw hts) (weightMono hu hN hw hsr) (weightSlope hb hu hN hw ht hts hsr hr)
    rw [triad, abs_mul, mul_comm |wedge _ _|]
    exact (mul_le_mul_of_nonneg_left hwg (abs_nonneg _)).trans hd
  · have hq : N ≤ radius q := le_of_not_ge hlow
    have hp := hq.trans hts
    have hk := hp.trans hsr
    have hz : triad W k p q = 0 := by
      rcases hw with rfl | rfl
      · simp only [triad, w, min_eq_right hk, min_eq_right hp, min_eq_right hq]
        ring
      · simp only [triad, v, w, min_eq_right hk, min_eq_right hp, min_eq_right hq,
          max_eq_left hk, max_eq_left hp, max_eq_left hq, div_eq_mul_inv]
        ring
    simp [hz, low, hlow]

private def TriadEstimate (N : ℝ) (W : Mode → ℝ) (k p q : Mode) (x y z : ℝ) : Prop :=
  |triad W k p q| * x * y * z ≤ 16 *
    (low N k * x * (W p * y^2 + W q * z^2) +
     low N p * y * (W q * z^2 + W k * x^2) +
     low N q * z * (W k * x^2 + W p * y^2))

private lemma sortedEstimate {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N)
    {k p q : Mode} (h : k + p + q = 0) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hts : radius q ≤ radius p) (hsr : radius p ≤ radius k) :
    TriadEstimate N W k p q x y z := by
  have hk := weightNonneg hN hw k
  have hp := weightNonneg hN hw p
  have hq := weightNonneg hN hw q
  have hk' := lowNonneg N k
  have hp' := lowNonneg N p
  have hq' := lowNonneg N q
  have hm : min (W k) (W p) * (2*(x*y)) ≤ W k * x^2 + W p * y^2 := by
    have hxy : 2*(x*y) ≤ x^2 + y^2 := by linarith only [sq_nonneg (x-y)]
    refine (mul_le_mul_of_nonneg_left hxy (le_min hk hp)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  unfold TriadEstimate
  calc
    _ ≤ 32 * low N q * min (W k) (W p) * x * y * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (sortedTriad hb hu hN hw h hts hsr) hx) hy) hz
    _ = 16 * (low N q * z * (min (W k) (W p) * (2*(x*y)))) := by ring
    _ ≤ 16 * (low N q * z * (W k * x^2 + W p * y^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (mul_nonneg hq' hz))
          (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

private lemma swapEstimate {N : ℝ} {W : Mode → ℝ} {k p q : Mode} {x y z : ℝ}
    (he : TriadEstimate N W k q p x z y) : TriadEstimate N W k p q x y z := by
  have hw : wedge p q = -wedge q p := by unfold wedge; ring
  have ht : triad W k p q = triad W k q p := by unfold triad; rw [hw]; ring
  unfold TriadEstimate at he ⊢
  rw [ht]
  simpa only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using he

private lemma cycleEstimate {N : ℝ} {W : Mode → ℝ} {k p q : Mode} {x y z : ℝ}
    (h : k + p + q = 0) (he : TriadEstimate N W p q k y z x) :
    TriadEstimate N W k p q x y z := by
  have hk : k = -(p+q) := add_eq_zero_iff_eq_neg.mp (by rwa [← add_assoc])
  have hw : wedge p q = wedge q k := by rw [hk]; simp [wedge]; ring
  have ht : triad W k p q = triad W p q k := by unfold triad; rw [hw]; ring
  unfold TriadEstimate at he ⊢
  rw [ht]
  simpa only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using he

private lemma largestFirst {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N)
    {k p q : Mode} (h : k + p + q = 0) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : radius p ≤ radius k) (hq : radius q ≤ radius k) :
    TriadEstimate N W k p q x y z := by
  rcases le_total (radius q) (radius p) with hqp | hpq
  · exact sortedEstimate hb hu hN hw h hx hy hz hqp hp
  · have h' : k + q + p = 0 := by rwa [add_right_comm]
    exact swapEstimate (sortedEstimate hb hu hN hw h' hx hz hy hpq hq)

/-- The fully symmetrized interaction is bounded by the untruncated gradient
at the smallest frequency. It vanishes for triples strictly above N. -/
theorem triad_bound {β N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N)
    {W : Mode → ℝ} (hw : W = w β N ∨ W = v β N)
    (k p q : Mode) (h : k + p + q = 0) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |triad W k p q| * x * y * z ≤ 16 *
      (low N k * x * (W p * y^2 + W q * z^2) +
       low N p * y * (W q * z^2 + W k * x^2) +
       low N q * z * (W k * x^2 + W p * y^2)) := by
  have hp : p + q + k = 0 := by rwa [add_comm _ k, ← add_assoc]
  have hq : q + k + p = 0 := by rwa [add_assoc, add_comm q]
  have hqCase (hkq : radius k ≤ radius q) (hpq : radius p ≤ radius q) :
      TriadEstimate N W k p q x y z :=
    cycleEstimate h (cycleEstimate hp (largestFirst hb hu hN hw hq hz hx hy hkq hpq))
  rcases le_total (radius p) (radius k) with hpk | hkp
  · rcases le_total (radius q) (radius k) with hqk | hkq
    · exact largestFirst hb hu hN hw h hx hy hz hpk hqk
    · exact hqCase hkq (hpk.trans hkq)
  · rcases le_total (radius q) (radius p) with hqp | hpq
    · exact cycleEstimate h (largestFirst hb hu hN hw hp hy hz hx hqp hkp)
    · exact hqCase (hkp.trans hpq) hpq

end DSQG.Power
