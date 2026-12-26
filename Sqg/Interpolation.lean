/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Moments
import Mathlib.Tactic.FieldSimp

/-!
# A scale-explicit Fourier interpolation estimate

A separable comparison kernel on the full lattice permits a real scale N ≥ 1.
Its uniform square-sum bound follows from an elementary telescoping series.
The mass controls the bottom frequencies and the mass minus the Hamiltonian
controls the middle frequencies. Only the tail needs the fifth Sobolev norm.
-/

@[expose] public section
noncomputable section
namespace DSQG

private def axis (N : ℝ) (z : ℤ) : ℝ := (N + |(z : ℝ)|)⁻¹

private def envelope (N : ℝ) (k : Mode) : ℝ := N * (axis N k.1 * axis N k.2)

private lemma half_line_sum {N : ℝ} (hN : 1 ≤ N) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((N + (j : ℝ))⁻¹)^2 ≤ 2 / N := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  let F (j : ℕ) := (N + (j : ℝ))⁻¹
  have step (x : ℝ) (hx : 1 ≤ x) : (x⁻¹)^2 ≤ 2 * (x⁻¹ - (x + 1)⁻¹) := by
    have hx' : 0 < x := zero_lt_one.trans_le hx
    field_simp
    linarith
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * (F j - F (j + 1)) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc] using
        step (N + j) (hN.trans (le_add_of_nonneg_right (Nat.cast_nonneg j)))
    _ = 2 * (F 0 - F n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
      have hn : 0 ≤ (N + (n : ℝ))⁻¹ := by positivity
      simp only [F, Nat.cast_zero, add_zero, div_eq_mul_inv]
      linarith

private lemma axis_square_sum {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun z : ℤ => axis N z ^ 2) ∧
    ∑' z : ℤ, axis N z ^ 2 ≤ 4 / N := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  let g (n : ℕ) := ((N + (n : ℝ))⁻¹)^2
  have hs : Summable g := summable_of_sum_range_le (fun _ => sq_nonneg _) (half_line_sum hN)
  have hb : ∑' n, g n ≤ 2 / N := hs.tsum_le_of_sum_range_le (half_line_sum hN)
  have hp (j : ℕ) : axis N j ^ 2 = g j := by
    simp [axis, g]
  have hn (j : ℕ) : axis N (-(j + 1 : ℤ)) ^ 2 ≤ g j := by
    simp only [axis, g, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity)]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) 2
  have h₁ : Summable (fun j : ℕ => axis N j ^ 2) := hs.congr (fun j => (hp j).symm)
  have h₂ : Summable (fun j : ℕ => axis N (-(j + 1 : ℤ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hn hs
  refine ⟨Summable.of_nat_of_neg_add_one h₁ h₂, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun z : ℤ => axis N z ^ 2) h₁ h₂]
  have hpos : (∑' j : ℕ, axis N j ^ 2) = ∑' j : ℕ, g j := tsum_congr hp
  have hneg := h₂.tsum_le_tsum hn hs
  exact (add_le_add (hpos.le.trans hb) (hneg.trans hb)).trans_eq (by ring)

private lemma envelope_bound {N : ℝ} (hN : 1 ≤ N) (s : Finset Mode) :
    ∑ k ∈ s, envelope N k ^ 2 ≤ 4 ^ 2 := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨hs, hb⟩ := axis_square_sum hN
  have hpos : 0 ≤ (fun z : ℤ => axis N z ^ 2) := fun z => sq_nonneg _
  have hss := hs.mul_of_nonneg hs hpos hpos
  calc
    _ = N^2 * ∑ k ∈ s, axis N k.1 ^ 2 * axis N k.2 ^ 2 := by
      simp only [envelope, mul_pow, Finset.mul_sum]
    _ ≤ N^2 * ∑' k : Mode, axis N k.1 ^ 2 * axis N k.2 ^ 2 :=
      mul_le_mul_of_nonneg_left (hss.sum_le_tsum s
        (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
    _ = N^2 * (∑' z : ℤ, axis N z ^ 2)^2 := by
      rw [← hs.tsum_mul_tsum hs hss, ← sq]
    _ ≤ N^2 * (4/N)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tsum_nonneg hpos) hb 2) (sq_nonneg _)
    _ = _ := by field_simp

private lemma envelope_lower {N : ℝ} (hN : 1 ≤ N) (k : Mode)
    {R : ℝ} (hr : radius k ≤ R) : N / (N + R)^2 ≤ envelope N k := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  simp only [envelope, axis, ← mul_inv]
  rw [← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left h0.le (by positivity) ?_
  rw [sq]
  exact mul_le_mul (add_le_add_right ((abs_fst_le_radius k).trans hr) _)
    (add_le_add_right ((abs_snd_le_radius k).trans hr) _) (by positivity)
    (add_nonneg h0.le ((radius_nonneg k).trans hr))

private lemma envelope_nonneg {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    0 ≤ envelope N k := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  unfold envelope axis
  positivity

private lemma envelope_mid {N : ℝ} (hN : 1 ≤ N) (k : Mode) (h : 3 / 2 < radius k)
    (h' : radius k ≤ N) :
    weight 1 k ≤ 16 * (N^2 * envelope N k * Real.sqrt (1 - (radius k)⁻¹)) := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  have hδ : (1 : ℝ) / 2 ≤ Real.sqrt (1 - (radius k)⁻¹) := by
    apply Real.le_sqrt_of_sq_le
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) h.le
    norm_num at hi
    linarith
  have he := envelope_lower hN k h'
  calc
    _ ≤ 16 * (N^2 * (N / (N + N)^2) * (1 / 2)) := by
      have hn : N^2 * (N / (N + N)^2) = N / 4 := by field_simp; ring
      rw [weight, pow_one, hn]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left he (sq_nonneg _)) hδ (by norm_num)
        (mul_nonneg (sq_nonneg _) (envelope_nonneg hN k))) (by norm_num)

private lemma envelope_high {N : ℝ} (hN : 1 ≤ N) (k : Mode) (h : N < radius k) :
    weight 1 k ≤ 16 * ((N^3)⁻¹ * envelope N k * weight 5 k) := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  have hr := radius_nonneg k
  have he := envelope_lower hN k (le_refl _)
  calc
    _ ≤ 16 * ((N^3)⁻¹ * (N / (N + radius k)^2) * weight 5 k) := by
      let r := radius k
      have hs : N^2 * (N + r)^2 ≤ 4 * (1 + r)^4 := by
        calc
          _ ≤ (1 + r)^2 * (2 * (1 + r))^2 := by
            apply mul_le_mul
            · exact pow_le_pow_left₀ h0.le (by dsimp [r]; linarith) 2
            · exact pow_le_pow_left₀ (add_nonneg h0.le hr) (by dsimp [r]; linarith) 2
            · exact sq_nonneg _
            · exact sq_nonneg _
          _ = _ := by ring
      have hp : 0 < 1 + radius k := by positivity
      have heq : 16 * ((N^3)⁻¹ * (N / (N + radius k)^2) * weight 5 k) =
          (1 + radius k) * (16 * (1 + radius k)^4 / (N^2 * (N + radius k)^2)) := by
        unfold weight
        field_simp
      rw [weight, pow_one, heq]
      refine le_mul_of_one_le_right hp.le ((le_div_iff₀ (by positivity)).mpr ?_)
      dsimp [r] at hs
      nlinarith [show 0 ≤ (1 + radius k)^4 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (weight_nonneg _ _)) (by norm_num)

private lemma envelope_pointwise {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    weight 1 k ≤ 16 * (envelope 1 k + N^2 * envelope N k * Real.sqrt (1 - (radius k)⁻¹)
      + (N^3)⁻¹ * envelope N k * weight 5 k) := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  have h₁ := envelope_nonneg (le_refl (1 : ℝ)) k
  have h₂ : 0 ≤ N^2 * envelope N k * Real.sqrt (1 - (radius k)⁻¹) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (envelope_nonneg hN k)) (Real.sqrt_nonneg _)
  have h₃ : 0 ≤ (N^3)⁻¹ * envelope N k * weight 5 k :=
    mul_nonneg (mul_nonneg (by positivity) (envelope_nonneg hN k)) (weight_nonneg _ _)
  rcases le_or_gt (radius k) (3 / 2) with h|h
  · have he := envelope_lower (le_refl (1 : ℝ)) k h
    have hl : weight 1 k ≤ 16 * envelope 1 k := by
      rw [weight, pow_one]
      norm_num at he
      linarith
    linarith
  rcases le_or_gt (radius k) N with h'|h'
  · linarith [envelope_mid hN k h h']
  · linarith [envelope_high hN k h']

private lemma envelope_sum {N : ℝ} (hN : 1 ≤ N) (s : Finset Mode) (g : Mode → ℝ)
    {E : ℝ} (he : ∑ k ∈ s, g k ^ 2 ≤ E) :
    ∑ k ∈ s, envelope N k * g k ≤ 4 * Real.sqrt E := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt s (envelope N) g).trans
  exact mul_le_mul ((Real.sqrt_le_sqrt (envelope_bound hN s)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)))
    (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (by norm_num)

private lemma weighted_squares {a : Field} (ha : Rapid a) (m : ℕ) :
    Summable (fun k => weight m k ^ 2 * ‖a k‖^2) := by
  have h : 0 ≤ (fun k => weight m k * ‖a k‖) :=
    fun k => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
  have hs := ha.summable_weight m
  have hi : Function.Injective (fun k : Mode => (k,k)) :=
    fun _ _ he => congrArg Prod.fst he
  refine ((hs.mul_of_nonneg hs h h).comp_injective hi).congr (fun k => ?_)
  simp only [Function.comp_apply]
  ring

private lemma defect_fraction (k : Mode) : 0 ≤ 1 - (radius k)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_radius hk))

private lemma excess_finite {a : Field} (ha : Rapid a) (s : Finset Mode) :
    ∑ k ∈ s, (Real.sqrt (1 - (radius k)⁻¹) * ‖a k‖)^2 ≤ excess a := by
  have hm : Summable (fun k => 1 * ‖a k‖^2) := by
    simpa [weight] using weighted_squares ha 0
  have hh : Summable (fun k => (radius k)⁻¹ * ‖a k‖^2) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (sub_nonneg.mp (defect_fraction k)) (sq_nonneg _)) hm
  have he (k : Mode) : (Real.sqrt (1 - (radius k)⁻¹) * ‖a k‖)^2 =
      1 * ‖a k‖^2 - (radius k)⁻¹ * ‖a k‖^2 := by
    rw [mul_pow, Real.sq_sqrt (defect_fraction _), sub_mul]
  simp only [he, excess, mass, ham, energy, ← hm.tsum_sub hh]
  exact (hm.sub hh).sum_le_tsum s (fun k _ => by rw [← he]; exact sq_nonneg _)

/-- At any real scale N ≥ 1, the Fourier gradient is bounded by three
contributions. The constant applies to arbitrarily large first-shell data. -/
theorem gradient_interpolation_explicit {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    (∑' k, weight 1 k * ‖a k‖) ≤ 64 *
      (Real.sqrt (mass a) + N^2 * Real.sqrt (excess a) + Real.sqrt (sob 5 a) / N^3) := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  apply (ha.summable_weight 1).tsum_le_of_sum_le
  intro s
  have hm : ∑ k ∈ s, ‖a k‖^2 ≤ mass a := by
    have hs := (weighted_squares ha 0).sum_le_tsum s (fun _ _ => by positivity)
    simpa [mass, energy, weight] using hs
  have hs : ∑ k ∈ s, (weight 5 k * ‖a k‖)^2 ≤ sob 5 a := by
    simpa only [mul_pow, sob, energy] using
      (weighted_squares ha 5).sum_le_tsum s (fun _ _ => by positivity)
  have h₁ := envelope_sum (le_refl (1 : ℝ)) s (fun k => ‖a k‖) hm
  have h₂ := envelope_sum hN s (fun k => Real.sqrt (1 - (radius k)⁻¹) * ‖a k‖)
    (excess_finite ha s)
  have h₃ := envelope_sum hN s (fun k => weight 5 k * ‖a k‖) hs
  calc
    _ ≤ 16 * ((∑ k ∈ s, envelope 1 k * ‖a k‖) +
          N^2 * (∑ k ∈ s, envelope N k * (Real.sqrt (1 - (radius k)⁻¹) * ‖a k‖)) +
          (N^3)⁻¹ * (∑ k ∈ s, envelope N k * (weight 5 k * ‖a k‖))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      exact (mul_le_mul_of_nonneg_right (envelope_pointwise hN k) (norm_nonneg (a k))).trans_eq
        (by ring)
    _ ≤ 16 * (4 * Real.sqrt (mass a) + N^2 * (4 * Real.sqrt (excess a)) +
        (N^3)⁻¹ * (4 * Real.sqrt (sob 5 a))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by norm_num)
    _ = _ := by ring

theorem gradient_interpolation : ∃ C : ℝ, 0 < C ∧ ∀ a : Field, Datum a → ∀ N : ℝ, 1 ≤ N →
    (∑' k, weight 1 k * ‖a k‖) ≤ C *
      (Real.sqrt (mass a) + N^2 * Real.sqrt (excess a) + Real.sqrt (sob 5 a) / N^3) :=
  ⟨64, by norm_num, fun _ ha _ hN => gradient_interpolation_explicit ha.2 hN⟩

end DSQG
