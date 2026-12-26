/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Estimates

/-! # Scalar comparison bounds

For a squared norm E, the inequality E' ≤ K √E E gives a lifespan
proportional to the inverse norm. The proof regularizes the reciprocal
by adding the fixed squared baseline N², so zeros are harmless.
-/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinBounds

open Set

variable {E : ℝ → ℝ} {S K N t : ℝ}

private theorem monotone_of_derivs
    (h : ∀ t ∈ Icc 0 S, ∃ d, HasDerivWithinAt E d (Icc 0 S) t ∧ 0 ≤ d) :
    MonotoneOn E (Icc 0 S) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (h t ht).choose_spec.1.continuousWithinAt
  · exact fun t ht =>
      ((h t (interior_subset ht)).choose_spec.1.mono interior_subset).differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd, hp⟩ := h t (interior_subset ht)
    rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact hp

/-- Grönwall inequality on a closed interval. -/
theorem gronwall
    (h : ∀ t ∈ Icc 0 S, ∃ d, HasDerivWithinAt E d (Icc 0 S) t ∧ d ≤ K * E t)
    (ht : t ∈ Icc 0 S) : E t ≤ E 0 * Real.exp (K * t) := by
  have hm : MonotoneOn (fun s => -(E s * Real.exp (-(K * s)))) (Icc 0 S) := by
    apply monotone_of_derivs
    intro s hs
    obtain ⟨d, hd, hb⟩ := h s hs
    have hel : HasDerivWithinAt (fun r => -(K * r)) (-K) (Icc 0 S) s := by
      have hl : HasDerivWithinAt (fun r : ℝ => r) 1 (Icc 0 S) s :=
        hasDerivWithinAt_id s _
      have hneg : HasDerivWithinAt (fun r => -(K * r)) (-(K * 1)) (Icc 0 S) s :=
        (hl.const_mul K).neg
      rw [mul_one] at hneg
      exact hneg
    refine ⟨_, (hd.mul hel.exp).neg, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(K * s))).le]
  have h' := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, neg_le_neg_iff] at h'
  rwa [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]

private theorem reciprocal_bound {e d : ℝ} (hN : 0 < N) (hK : 0 < K) (he : 0 ≤ e)
    (hd : d ≤ K * Real.sqrt e * e) : d / (e + N^2)^2 ≤ K / N := by
  have hs : Real.sqrt e * N ≤ e + N^2 := by
    nlinarith only [sq_nonneg (Real.sqrt e - N), Real.sq_sqrt he, he, sq_nonneg N]
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hN]
  calc
    d * N ≤ (K * Real.sqrt e * e) * N := mul_le_mul_of_nonneg_right hd hN.le
    _ = K * ((Real.sqrt e * N) * e) := by ring
    _ ≤ K * ((e + N^2) * (e + N^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hs (le_add_of_nonneg_right (sq_nonneg N)) he (by positivity)) hK.le
    _ = K * (e + N^2)^2 := by ring

/-- On [0,(4KN)⁻¹], initial squared norm bounded by N² implies
a strict margin below the squared norm (2N)². -/
theorem short_time (hK : 0 < K) (hN : 0 < N)
    (hS : S ≤ (4 * K * N)⁻¹) (he : ∀ s ∈ Icc 0 S, 0 ≤ E s) (h0 : E 0 ≤ N^2)
    (h : ∀ s ∈ Icc 0 S, ∃ d, HasDerivWithinAt E d (Icc 0 S) s ∧
      d ≤ K * Real.sqrt (E s) * E s)
    (ht : t ∈ Icc 0 S) : E t ≤ 3 * N^2 := by
  have hm : MonotoneOn (fun s => (E s + N^2)⁻¹ + K / N * s) (Icc 0 S) := by
    apply monotone_of_derivs
    intro s hs
    obtain ⟨d, hd, hb⟩ := h s hs
    have hp : 0 < E s + N^2 := add_pos_of_nonneg_of_pos (he s hs) (by positivity)
    refine ⟨_, ((hd.add_const (N^2)).inv hp.ne').add
      ((hasDerivWithinAt_id s (Icc 0 S)).const_mul (K/N)), ?_⟩
    rw [neg_div, mul_one]
    linarith only [reciprocal_bound hN hK (he s hs) hb]
  have hz : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hlow : (2*N^2)⁻¹ ≤ (E t + N^2)⁻¹ + K/N*t := by
    have h' := hm hz ht ht.1
    simp only [mul_zero, add_zero] at h'
    exact le_trans (inv_anti₀ (add_pos_of_nonneg_of_pos (he 0 hz) (by positivity))
      (by linarith only [h0])) h'
  have hhigh : K/N*t ≤ (4*N^2)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_left (ht.2.trans hS) (by positivity : 0 ≤ K/N)) ?_
    exact le_of_eq (by field_simp)
  have hid : (2*N^2)⁻¹ = 2 * (4*N^2)⁻¹ := by field_simp; norm_num
  have hfinal : (4*N^2)⁻¹ ≤ (E t + N^2)⁻¹ := by
    linarith only [hlow, hhigh, hid]
  have hpos : 0 < E t + N^2 := add_pos_of_nonneg_of_pos (he t ht) (by positivity)
  have hi := (inv_le_inv₀ (by positivity : 0 < 4 * N^2) hpos).mp hfinal
  linarith only [hi]

end DSQG.GalerkinBounds
