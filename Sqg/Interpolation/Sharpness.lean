/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Moments
import Mathlib.Tactic.Tauto

/-!
# Necessity of the scale in the Fourier gradient estimate

A family of trigonometric polynomials on square frequency boxes tests all
three coefficients in the estimate. This is a statement about initial data.
-/

@[expose] public section
noncomputable section
namespace DSQG

private def packet (K : ℕ) : Field :=
  cut (2*K) (fun k => if k = 0 then 0 else 1)

private lemma packet_datum (K : ℕ) : Datum (packet K) := by
  refine ⟨⟨by simp [packet, cut], ?_⟩, rapid_cut _ _⟩
  intro k
  simp [packet, cut, inBox]

private lemma packet_norm (K : ℕ) (k : Mode) : ‖packet K k‖ ≤ 1 := by
  simp only [packet, cut]
  split_ifs <;> simp

private lemma packet_lower {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ)^3 ≤ ∑' k, weight 1 k * ‖packet K k‖ := by
  let I := Finset.Ico (K : ℤ) (2 * K)
  have hcard : I.card = K := by
    rw [show I = Finset.Ico (K : ℤ) (2 * K) by rfl, Int.card_Ico]
    omega
  have hstep (k : Mode) (hk : k ∈ I ×ˢ I) : (K : ℝ) ≤ weight 1 k * ‖packet K k‖ := by
    simp only [I, Finset.mem_product, Finset.mem_Ico] at hk
    have hx : (K : ℤ) ≤ k.1 := hk.1.1
    have hn : k ≠ 0 := by
      intro h
      subst k
      simp only [Prod.fst_zero] at hx
      omega
    have hi : inBox (2*K) k := by
      simp only [inBox, abs_le, Nat.cast_mul, Nat.cast_ofNat]
      omega
    have hx' : (K : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hx
    have hr := hx'.trans ((le_abs_self _).trans (abs_fst_le_radius k))
    simp only [packet, cut, ite_eq_left hi, ite_eq_right hn, norm_one, mul_one, weight, pow_one]
    linarith
  calc
    _ = ∑ _k ∈ I ×ˢ I, (K : ℝ) := by
      rw [Finset.sum_const, Finset.card_product, hcard, nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ ∑ k ∈ I ×ˢ I, weight 1 k * ‖packet K k‖ := Finset.sum_le_sum hstep
    _ ≤ _ := ((packet_datum K).2.summable_weight 1).sum_le_tsum _
      (fun _ _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))

private lemma packet_upper {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    Real.sqrt (sob m (packet K)) ≤ (5 * (K : ℝ))^(m+1) := by
  let J := Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ))
  have hcard : J.card = 4*K+1 := by
    rw [show J = Finset.Icc (-(2 * (K : ℤ))) (2 * K) by rfl, Int.card_Icc]
    omega
  have h0 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hcard' : ((J ×ˢ J).card : ℝ) ≤ (5 * (K : ℝ))^2 := by
    rw [Finset.card_product, hcard, Nat.cast_mul, ← sq]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hstep (k : Mode) (hk : k ∈ J ×ˢ J) :
      weight m k ^ 2 * ‖packet K k‖^2 ≤ ((5 * (K : ℝ))^m)^2 := by
    simp only [J, Finset.mem_product, Finset.mem_Icc] at hk
    have hx : |(k.1 : ℝ)| ≤ 2 * K := by
      rw [abs_le]
      exact_mod_cast hk.1
    have hy : |(k.2 : ℝ)| ≤ 2 * K := by
      rw [abs_le]
      exact_mod_cast hk.2
    have hr : radius k ≤ 4 * K := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [radius_sq]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at h1 h2
      nlinarith [sq_nonneg (K : ℝ)]
    have hw : weight m k ≤ (5 * (K : ℝ))^m :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg k)) (by linarith) m
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (packet_norm _ _) (n := 2))).trans
        (pow_le_pow_left₀ (weight_nonneg _ _) hw 2)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold sob energy
  rw [tsum_eq_sum (s := J ×ˢ J)]
  · calc
      _ ≤ ∑ _k ∈ J ×ˢ J, ((5 * (K : ℝ))^m)^2 := Finset.sum_le_sum hstep
      _ ≤ (5 * (K : ℝ))^2 * ((5 * (K : ℝ))^m)^2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard' (sq_nonneg _)
      _ = _ := by rw [pow_succ (5 * (K : ℝ)) m]; ring
  · intro k hk
    have h : ¬ inBox (2*K) k := by
      simpa only [inBox, abs_le, Finset.mem_product, Finset.mem_Icc, J, Nat.cast_mul,
        Nat.cast_ofNat] using hk
    simp [packet, cut, h]

private lemma packet_mass {K : ℕ} (hK : 1 ≤ K) :
    Real.sqrt (mass (packet K)) ≤ 5 * (K : ℝ) := by
  simpa [sob, mass, energy, weight] using packet_upper hK 0

private lemma packet_excess {K : ℕ} (hK : 1 ≤ K) :
    Real.sqrt (excess (packet K)) ≤ 5 * (K : ℝ) := by
  have h : 0 ≤ ham (packet K) := tsum_nonneg (fun _ =>
    mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))
  exact (Real.sqrt_le_sqrt (sub_le_self _ h)).trans (packet_mass hK)

/-- The coefficient of the fifth derivative cannot be made arbitrarily
small at fixed coefficients of the mass and the excess. -/
theorem interpolation_tradeoff {M E H : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (h : ∀ a : Field, Datum a → (∑' k, weight 1 k * ‖a k‖) ≤
      M * Real.sqrt (mass a) + E * Real.sqrt (excess a) + H * Real.sqrt (sob 5 a)) :
    1 ≤ 31250 * H * (Real.sqrt (10 * (M + E)) + 2)^3 := by
  let R := Real.sqrt (10 * (M + E))
  let K := ⌈R⌉₊ + 1
  have hK : 1 ≤ K := Nat.succ_pos _
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hupper : (K : ℝ) ≤ R + 2 := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hR]
  have hlower : R ≤ (K : ℝ) := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil R]
  have hsq : 10 * (M + E) ≤ (K : ℝ)^2 :=
    (Real.sq_sqrt (by positivity : 0 ≤ 10 * (M + E))).symm.le.trans
      (pow_le_pow_left₀ hR hlower 2)
  have hh : (K : ℝ)^3 ≤ M * (5*K) + E * (5*K) + H * (5*K)^6 := by
    apply (packet_lower hK).trans
    apply (h (packet K) (packet_datum K)).trans
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (packet_mass hK) hM)
        (mul_le_mul_of_nonneg_left (packet_excess hK) hE))
      (mul_le_mul_of_nonneg_left (packet_upper hK 5) hH)
  have hsmall : 2 * (M * (5*K) + E * (5*K)) ≤ (K : ℝ)^3 := by
    linarith only [mul_le_mul_of_nonneg_right hsq hK0.le]
  have hlarge : 1 ≤ 31250 * H * (K : ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos hK0 3)
    linarith only [hsmall, hh]
  exact hlarge.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hK0.le hupper 3) (by positivity))

/-- With the mass coefficient fixed and the excess coefficient at most a
constant times N², the high-frequency coefficient is bounded below by a
positive constant times N⁻³. This tests the power in gradient_interpolation. -/
theorem gradient_high_scale_necessary {A B N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hN : 1 ≤ N)
    (h : ∀ a : Field, Datum a → (∑' k, weight 1 k * ‖a k‖) ≤
      A * (Real.sqrt (mass a) + N^2 * Real.sqrt (excess a)) + B * Real.sqrt (sob 5 a)) :
    1 ≤ 31250 * (Real.sqrt (20 * A) + 2)^3 * (B * N^3) := by
  have h0 : 0 < N := zero_lt_one.trans_le hN
  have ht := interpolation_tradeoff hA (mul_nonneg hA (sq_nonneg N)) hB
    (fun a ha => (h a ha).trans_eq (by ring))
  have h1 : 1 ≤ N^2 := one_le_pow₀ hN
  have hs : Real.sqrt (10 * (A + A * N^2)) ≤ Real.sqrt (20 * A) * N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1 hA]
  calc
    _ ≤ 31250 * B * (Real.sqrt (10 * (A + A * N^2)) + 2)^3 := ht
    _ ≤ 31250 * B * ((Real.sqrt (20 * A) + 2) * N)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hs, hN]) 3) (by positivity)
    _ = _ := by ring

/-- The four unit modes force the mass term to remain present when the
coefficient H of the fifth derivative tends to zero. -/
theorem interpolation_bottom_necessary {M E H : ℝ}
    (h : ∀ a : Field, Datum a → (∑' k, weight 1 k * ‖a k‖) ≤
      M * Real.sqrt (mass a) + E * Real.sqrt (excess a) + H * Real.sqrt (sob 5 a)) :
    4 ≤ M + 32 * H := by
  let p : Mode := (1, 0)
  let q : Mode := (0, 1)
  let s : Finset Mode := {p, -p, q, -q}
  let a : Field := fun k => if k ∈ s then 1 else 0
  have hcard : s.card = 4 := by dsimp [s, p, q]; decide
  have hr (k : Mode) (hk : k ∈ s) : radius k = 1 := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> norm_num [p, q, radius]
  have hs (k : Mode) : -k ∈ s ↔ k ∈ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have ha : Datum a := by
    refine ⟨⟨?_, fun k => ?_⟩, fun m => ?_⟩
    · exact ite_eq_right (fun hk => by simpa using hr 0 hk)
    · simp [a, hs k]
    · exact summable_of_ne_finset_zero (s := s) (fun k hk => by simp [a, hk])
  have he (w : Mode → ℝ) (c : ℝ) (hw : ∀ k ∈ s, w k = c) : energy w a = 4 * c := by
    unfold energy
    rw [tsum_eq_sum (s := s) (fun k hk => by simp [a, hk])]
    calc
      _ = ∑ _k ∈ s, c := Finset.sum_congr rfl (fun k hk => by simp [a, hk, hw k hk])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
  have hg : (∑' k, weight 1 k * ‖a k‖) = 4 * 2 := by
    have e : (∑' k, weight 1 k * ‖a k‖) = energy (weight 1) a := by
      exact tsum_congr (fun k => by by_cases hk : k ∈ s <;> simp [a, hk])
    exact e.trans (he _ _ (fun k hk => by norm_num [weight, hr k hk]))
  have hm : mass a = 4 * 1 := he _ _ (fun _ _ => rfl)
  have hx : ham a = 4 * 1 := he _ _ (fun k hk => by simp [hr k hk])
  have hy : sob 5 a = 4 * 1024 := he _ _ (fun k hk => by norm_num [weight, hr k hk])
  have h4 : Real.sqrt (4 * 1) = 2 := by
    rw [show (4 : ℝ) * 1 = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h64 : Real.sqrt (4 * 1024) = 64 := by
    rw [show (4 : ℝ) * 1024 = 64^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hi := h a ha
  rw [hg, excess, hm, hx, hy, sub_self, Real.sqrt_zero, h4, h64] at hi
  linarith

end DSQG
