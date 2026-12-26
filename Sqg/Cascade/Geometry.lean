/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
import Mathlib.Tactic.FieldSimp

/-! # The symmetric triad coefficient for two truncated moments -/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

def triad (W : Mode → ℝ) (k p q : Mode) : ℝ :=
  wedge p q * (W k * ((radius p)⁻¹ - (radius q)⁻¹) +
    W p * ((radius q)⁻¹ - (radius k)⁻¹) + W q * ((radius k)⁻¹ - (radius p)⁻¹))

private lemma weightNonneg {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    (k : Mode) : 0 ≤ W k := by
  have h : 0 ≤ w N k := pow_nonneg (le_min (radius_nonneg k) (zero_le_one.trans hN)) _
  rcases hw with rfl | rfl
  · exact h
  · exact div_nonneg h ((radius_nonneg k).trans (le_max_left _ _))

private lemma lowNonneg (N : ℝ) (k : Mode) : 0 ≤ low N k := by
  unfold low
  split
  · exact radius_nonneg k
  · exact le_rfl

private lemma vIdentity {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    v N k * radius k = (min (radius k) N)^4 / N := by
  have hn := zero_lt_one.trans_le hN
  have hm : 0 < max (radius k) N := hn.trans_le (le_max_right _ _)
  rw [v, w, div_mul_eq_mul_div, div_eq_div_iff hm.ne' hn.ne',
    pow_succ (min (radius k) N) 3]
  calc
    _ = (min (radius k) N)^3 * (radius k * N) := mul_assoc _ _ _
    _ = _ := by rw [mul_assoc _ (min _ _), min_mul_max]

/-- Multiplying the weight by the radius removes the decreasing tail of v. -/
private lemma weightMono {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {k p : Mode} (hpk : radius p ≤ radius k) :
    W p * radius p ≤ W k * radius k := by
  have h0 := le_min (radius_nonneg p) (zero_le_one.trans hN)
  have h := min_le_min_right N hpk
  rcases hw with rfl | rfl
  · exact mul_le_mul (pow_le_pow_left₀ h0 h 3) hpk (radius_nonneg p)
      (weightNonneg hN (Or.inl rfl) k)
  · rw [vIdentity hN, vIdentity hN]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h 4) (zero_le_one.trans hN)

private lemma cappedSlopes {N R S T : ℝ} (hN : 1 ≤ N)
    (ht : 0 ≤ T) (hts : T ≤ S) (hsr : S ≤ R) (hr : R ≤ S + T) :
    ((min R N)^3 - (min S N)^3) * S ≤ 12 * T * (min S N)^3 ∧
    ((min R N)^4 - (min S N)^4) * S ≤ 32 * T * (min S N)^4 := by
  have hs := ht.trans hts
  rcases le_total N S with h | h
  · rw [min_eq_right (h.trans hsr), min_eq_right h, sub_self, zero_mul, sub_self, zero_mul]
    have hn := zero_le_one.trans hN
    constructor <;> positivity
  rw [min_eq_left h]
  have hl : S ≤ min R N := le_min hsr h
  have hu : min R N ≤ 2*S := (min_le_left _ _).trans (by linarith only [hts, hr])
  have hd : min R N - S ≤ T := by linarith only [min_le_left R N, hr]
  have hd' (n : ℕ) : ((min R N)^n - S^n) * S ≤ T * n * (2*S)^(n-1) * S := by
    have h3 := abs_pow_sub_pow_le (min R N) S n
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (hs.trans hl),
      abs_of_nonneg hs, max_eq_left hl] at h3
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h3.trans ?_)) hs
    exact mul_le_mul (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (hs.trans hl) hu _) (pow_nonneg (hs.trans hl) _) (by positivity)
  exact ⟨(hd' 3).trans_eq (by norm_num; ring), (hd' 4).trans_eq (by norm_num; ring)⟩

/-- Oscillation of r W(r) between the two largest frequencies.
The smaller frequency bounds the separation of those radii. -/
private lemma weightSlope {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {k p q : Mode} (hts : radius q ≤ radius p)
    (hsr : radius p ≤ radius k) (hr : radius k ≤ radius p + radius q) :
    (W k * radius k - W p * radius p) * radius p ≤
      32 * radius q * (W p * radius p) := by
  have ht := radius_nonneg q
  have hs := ht.trans hts
  have hk := hs.trans hsr
  have hw0 : 0 ≤ w N p := weightNonneg hN (Or.inl rfl) p
  obtain ⟨hc, hd⟩ := cappedSlopes hN ht hts hsr hr
  have hsum : radius k ≤ 2 * radius p := by linarith only [hts, hr]
  have hdiff : radius k - radius p ≤ radius q := by linarith only [hr]
  rcases hw with rfl | rfl
  · change (w N k - w N p) * radius p ≤ 12 * radius q * w N p at hc
    calc
      _ = radius k * ((w N k - w N p) * radius p) +
            (radius k - radius p) * (w N p * radius p) := by ring
      _ ≤ 2 * radius p * (12 * radius q * w N p) + radius q * (w N p * radius p) := by
          exact add_le_add
            ((mul_le_mul_of_nonneg_left hc hk).trans
              (mul_le_mul_of_nonneg_right hsum (by positivity)))
            (mul_le_mul_of_nonneg_right hdiff (by positivity))
      _ = 25 * radius q * (w N p * radius p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) ht) (by positivity)
  · simp only [vIdentity hN, ← sub_div, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd (zero_le_one.trans hN)

/-- Multiply the determinant by RST, then group the terms as two differences
of r W(r). This controls both weights by the same monotonicity argument. -/
private lemma determinantBound {R S T A B C : ℝ}
    (ht : 0 < T) (hts : T ≤ S) (hsr : S ≤ R) (hr : R ≤ S + T)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hcb : C * T ≤ B * S) (hba : B * S ≤ A * R)
    (hd : (A * R - B * S) * S ≤ 32 * T * (B * S)) :
    |A * (S⁻¹ - T⁻¹) + B * (T⁻¹ - R⁻¹) + C * (R⁻¹ - S⁻¹)| * (S * T)
      ≤ 33 * T * min A B := by
  have hs := ht.trans_le hts
  have hr0 := hs.trans_le hsr
  have he : (A * (S⁻¹ - T⁻¹) + B * (T⁻¹ - R⁻¹) + C * (R⁻¹ - S⁻¹)) * (R * (S * T))
       = (B * S - A * R) * (S - T) + (B * S - C * T) * (R - S) := by
    field_simp
    ring
  have ha : |(B * S - A * R) * (S - T)| ≤ 32 * T * (B * S) := by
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
    _ ≤ 32 * T * (B * S) + B * S * T := (abs_add_le _ _).trans (add_le_add ha hh)
    _ = 33 * T * (B * S) := by ring
    _ ≤ 33 * T * (min A B * R) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private lemma sortedTriad {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {k p q : Mode} (h : k + p + q = 0) (hts : radius q ≤ radius p) (hsr : radius p ≤ radius k) :
    |triad W k p q| ≤ 33 * low N q * min (W k) (W p) := by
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
      (weightMono hN hw hts) (weightMono hN hw hsr) (weightSlope hN hw hts hsr hr)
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
  |triad W k p q| * x * y * z ≤ 64 *
    (low N k * x * (W p * y^2 + W q * z^2) +
     low N p * y * (W q * z^2 + W k * x^2) +
     low N q * z * (W k * x^2 + W p * y^2))

private lemma sortedEstimate {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {k p q : Mode} (h : k + p + q = 0) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hts : radius q ≤ radius p) (hsr : radius p ≤ radius k) :
    TriadEstimate N W k p q x y z := by
  have hk := weightNonneg hN hw k
  have hp := weightNonneg hN hw p
  have hq := weightNonneg hN hw q
  have hk' := lowNonneg N k
  have hp' := lowNonneg N p
  have hq' := lowNonneg N q
  have hm : min (W k) (W p) * (x*y) ≤ W k * x^2 + W p * y^2 := by
    have hxy : x*y ≤ x^2 + y^2 := by linarith only [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
    refine (mul_le_mul_of_nonneg_left hxy (le_min hk hp)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  unfold TriadEstimate
  calc
    _ ≤ 33 * low N q * min (W k) (W p) * x * y * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (sortedTriad hN hw h hts hsr) hx) hy) hz
    _ = 33 * (low N q * z * (min (W k) (W p) * (x*y))) := by ring
    _ ≤ 64 * (low N q * z * (W k * x^2 + W p * y^2)) :=
        mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hm (mul_nonneg hq' hz))
          (mul_nonneg (mul_nonneg hq' hz) (mul_nonneg (le_min hk hp) (mul_nonneg hx hy)))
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

private lemma largestFirst {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    {k p q : Mode} (h : k + p + q = 0) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : radius p ≤ radius k) (hq : radius q ≤ radius k) :
    TriadEstimate N W k p q x y z := by
  rcases le_total (radius q) (radius p) with hqp | hpq
  · exact sortedEstimate hN hw h hx hy hz hqp hp
  · have h' : k + q + p = 0 := by rwa [add_right_comm]
    exact swapEstimate (sortedEstimate hN hw h' hx hz hy hpq hq)

/-- The fully symmetrized interaction is bounded by the untruncated gradient
at the smallest frequency. It vanishes for triples strictly above N. -/
theorem triad_bound {N : ℝ} (hN : 1 ≤ N) {W : Mode → ℝ} (hw : W = w N ∨ W = v N)
    (k p q : Mode) (h : k + p + q = 0) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |triad W k p q| * x * y * z ≤ 64 *
      (low N k * x * (W p * y^2 + W q * z^2) +
       low N p * y * (W q * z^2 + W k * x^2) +
       low N q * z * (W k * x^2 + W p * y^2)) := by
  have hp : p + q + k = 0 := by rwa [add_comm _ k, ← add_assoc]
  have hq : q + k + p = 0 := by rwa [add_assoc, add_comm q]
  have hqCase (hkq : radius k ≤ radius q) (hpq : radius p ≤ radius q) :
      TriadEstimate N W k p q x y z :=
    cycleEstimate h (cycleEstimate hp (largestFirst hN hw hq hz hx hy hkq hpq))
  rcases le_total (radius p) (radius k) with hpk | hkp
  · rcases le_total (radius q) (radius k) with hqk | hkq
    · exact largestFirst hN hw h hx hy hz hpk hqk
    · exact hqCase hkq (hpk.trans hkq)
  · rcases le_total (radius q) (radius p) with hqp | hpq
    · exact cycleEstimate h (largestFirst hN hw hp hy hz hx hqp hkp)
    · exact hqCase (hkp.trans hpq) hpq

end DSQG.Cascade
