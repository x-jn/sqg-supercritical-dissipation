/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Low Fourier modes and the cubic truncated moment

There are exactly 8m lattice points on the square shell of sup radius m > 0.
The reciprocal Euclidean radius on that shell is at most 1/m. Cauchy–Schwarz
therefore gives the bound with no logarithmic loss at a real cutoff.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

private def square (n : ℕ) : Finset Mode :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

private lemma mem_square {n : ℕ} {k : Mode} : k ∈ square n ↔ inBox n k := by
  simp [square, inBox, abs_le]

private lemma card_square (n : ℕ) : (square n).card = (2*n+1)^2 := by
  have hc : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  rw [square, Finset.card_product, hc, sq]

private lemma square_succ (n : ℕ) : square n ⊆ square (n+1) := by
  intro k hk
  simp only [mem_square, inBox] at hk ⊢
  omega

private lemma shell (n : ℕ) :
    ∑ k ∈ square (n+1) \ square n, (radius k)⁻¹ ≤ 8 := by
  have hc : (square (n+1) \ square n).card = 8*(n+1) := by
    rw [Finset.card_sdiff_of_subset (square_succ n), card_square, card_square,
      show (2*(n+1)+1)^2 = 8*(n+1)+(2*n+1)^2 by ring, Nat.add_sub_cancel]
  have hrad (k : Mode) (hk : k ∈ square (n+1) \ square n) : (n : ℝ) + 1 ≤ radius k := by
    have h := (Finset.mem_sdiff.mp hk).2
    simp only [mem_square, inBox] at h
    have hbig : (n:ℤ) + 1 ≤ |k.1| ∨ (n:ℤ) + 1 ≤ |k.2| := by omega
    rcases hbig with h1 | h2
    · exact le_trans (by exact_mod_cast h1) (abs_fst_le_radius k)
    · exact le_trans (by exact_mod_cast h2) (abs_snd_le_radius k)
  calc
    _ ≤ ∑ _k ∈ square (n+1) \ square n, ((n : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum (fun k hk => by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (hrad k hk))
    _ = 8 := by
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      push_cast
      field_simp

private lemma inv_sum (n : ℕ) : ∑ k ∈ square n, (radius k)⁻¹ ≤ 8 * (n:ℝ) := by
  induction n with
  | zero => simp [square, radius]
  | succ n ih =>
    rw [← Finset.sum_sdiff (square_succ n), Nat.cast_succ]
    exact (add_le_add (shell n) ih).trans_eq (by ring)

private lemma cubic_nonneg {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ w N k :=
  pow_nonneg (le_min (radius_nonneg _) hN) _

private lemma pointwise {N : ℝ} (hN : 0 ≤ N) (a : Field) (k : Mode) :
    low N k * ‖a k‖ ≤ Real.sqrt ((radius k)⁻¹) * Real.sqrt (w N k * ‖a k‖^2) := by
  have hw := cubic_nonneg hN k
  have hr := radius_nonneg k
  by_cases hk : radius k ≤ N
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      low, ite_eq_left hk, w, min_eq_left hk]
    rcases hr.eq_or_lt with hz | hp
    · simp [← hz]
    · field_simp
      exact le_rfl
  · rw [low, ite_eq_right hk, zero_mul]
    positivity

/-- The estimate holds also for cutoffs below the first nonzero lattice mode. -/
theorem Gradient.bound_sqrt_eight {a : Field} (ha : Rapid a) {N : ℝ} (hN : 0 ≤ N) :
    grad N a ≤ Real.sqrt 8 * Real.sqrt (N * Y N a) := by
  let n := ⌊N⌋.toNat
  have hfloor : (n : ℤ) = ⌊N⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hN)
  have hn : (n : ℝ) ≤ N := by
    simpa only [← hfloor, Int.cast_natCast] using Int.floor_le N
  have hbox (k : Mode) (hk : radius k ≤ N) : k ∈ square n := by
    rw [mem_square, inBox, hfloor]
    exact ⟨Int.le_floor.mpr (by simpa using (abs_fst_le_radius k).trans hk),
      Int.le_floor.mpr (by simpa using (abs_snd_le_radius k).trans hk)⟩
  have hseries : Summable (fun k => w N k * ‖a k‖^2) := by
    apply ha.energy_series (m := 3) (w := w N)
    intro k
    rw [abs_of_nonneg (cubic_nonneg hN k)]
    exact pow_le_pow_left₀ (le_min (radius_nonneg _) hN)
      ((min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)) 3
  have hy : ∑ k ∈ square n, w N k * ‖a k‖^2 ≤ Y N a :=
    hseries.sum_le_tsum _ (fun k _ => mul_nonneg (cubic_nonneg hN k) (sq_nonneg _))
  have hc := Real.sum_sqrt_mul_sqrt_le (square n)
    (fun k => inv_nonneg.mpr (radius_nonneg k))
    (fun k => mul_nonneg (cubic_nonneg hN k) (sq_nonneg ‖a k‖))
  calc
    _ = ∑ k ∈ square n, low N k * ‖a k‖ := by
      refine tsum_eq_sum (fun k hk => ?_)
      rw [low, ite_eq_right (mt (hbox k) hk), zero_mul]
    _ ≤ _ := (Finset.sum_le_sum (fun k _ => pointwise hN a k)).trans hc
    _ ≤ Real.sqrt (8 * N) * Real.sqrt (Y N a) :=
      mul_le_mul (Real.sqrt_le_sqrt ((inv_sum n).trans
        (mul_le_mul_of_nonneg_left hn (by norm_num)))) (Real.sqrt_le_sqrt hy)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8), Real.sqrt_mul hN, mul_assoc]

theorem grad_bound {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    grad N a ≤ 64 * Real.sqrt (N * Y N a) := by
  refine (Gradient.bound_sqrt_eight ha (zero_le_one.trans hN)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Real.sqrt_nonneg _)

/-- Square-supported, real trigonometric polynomials already force the power
of the cutoff in the gradient estimate. Their nonzero coefficients are r⁻². -/
theorem Gradient.saturation {N : ℝ} (hN : 2 ≤ N) :
    ∃ a : Field, Datum a ∧ N < Y N a ∧ grad N a = Y N a := by
  let n := ⌊N/2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlo : 2 * (n : ℝ) ≤ N := by
    have h : (n : ℝ) ≤ N / 2 := Nat.floor_le (by linarith)
    linarith
  have hhi : N < 2 * ((n : ℝ) + 1) := by
    have h : N / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let s := (square n).erase 0
  have hc : s.card = 4*n*(n+1) := by
    have hz : (0 : Mode) ∈ square n := by simp [square]
    unfold s
    rw [Finset.card_erase_of_mem hz, card_square,
      show (2*n+1)^2 = 4*n*(n+1)+1 by ring, Nat.add_sub_cancel]
  have hrad (k : Mode) (hk : k ∈ s) : 0 < radius k ∧ radius k ≤ 2*n := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
    have hu := mem_square.mp hmem
    have hx : |(k.1 : ℝ)| ≤ n := by exact_mod_cast hu.1
    have hy : |(k.2 : ℝ)| ≤ n := by exact_mod_cast hu.2
    refine ⟨zero_lt_one.trans_le (one_le_radius hne), le_of_sq_le_sq ?_ (by positivity)⟩
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hx' hy'
    rw [radius_sq]
    nlinarith
  have hi : N < ∑ k ∈ s, (radius k)⁻¹ := by
    calc
      _ < 2 * ((n : ℝ) + 1) := hhi
      _ = ∑ _k ∈ s, (2 * (n : ℝ))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, hc]
        push_cast
        field_simp
        norm_num
      _ ≤ _ := Finset.sum_le_sum (fun k hk => by
        simpa only [one_div] using one_div_le_one_div_of_le (hrad k hk).1 (hrad k hk).2)
  let a : Field := cut n (fun k => (((radius k)⁻¹ ^ 2 : ℝ) : ℂ))
  have ha : Datum a := by
    refine ⟨⟨by simp [a, cut], ?_⟩, rapid_cut _ _⟩
    intro k
    simp [a, cut, inBox]
  have hm (k : Mode) (hk : k ∈ s) : ‖a k‖ = (radius k)⁻¹ ^ 2 := by
    unfold a
    rw [cut, ite_eq_left (mem_square.mp (Finset.mem_erase.mp hk).2)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hz (k : Mode) (hk : k ∉ s) : a k = 0 := by
    by_cases he : k = 0
    · rw [he]; exact ha.1.1
    · have h : ¬ inBox n k := fun hp' => hk (Finset.mem_erase.mpr ⟨he, mem_square.mpr hp'⟩)
      simp [a, cut, h]
  have hY : Y N a = ∑ k ∈ s, (radius k)⁻¹ := by
    unfold Y energy
    rw [tsum_eq_sum (s := s) (fun k hk => by simp [hz k hk])]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    obtain ⟨hpos, hr⟩ := hrad k hk
    rw [w, min_eq_left (hr.trans hlo), hm k hk]
    field_simp
  refine ⟨a, ha, hi.trans_eq hY.symm, ?_⟩
  rw [hY, grad, tsum_eq_sum (s := s) (fun k hk => by simp [hz k hk])]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨hpos, hr⟩ := hrad k hk
  rw [low, ite_eq_left (hr.trans hlo), hm k hk]
  field_simp

/-- In any bound by a multiple of the truncated norm, the square of the
multiplier must grow at least linearly with the cutoff. -/
theorem Gradient.factor_necessary {N C : ℝ} (hN : 2 ≤ N)
    (h : ∀ a : Field, Datum a → grad N a ≤ C * Real.sqrt (Y N a)) :
    N < C^2 := by
  obtain ⟨a, ha, hy, he⟩ := Gradient.saturation hN
  have hs : 0 < Y N a := lt_trans (by linarith) hy
  have hp : Real.sqrt (Y N a) ≤ C := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hs)
    rw [← sq, Real.sq_sqrt hs.le]
    exact he.symm.le.trans (h a ha)
  exact hy.trans_le ((Real.sq_sqrt hs.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2))

end DSQG.Cascade
