/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Geometry
import Mathlib.Tactic.FieldSimp

/-!
# The velocity-gradient bound from critical truncated energies

For an annulus of inner radius L the unweighted gradient costs at most
20 B L^β. The kernel cuts this down by a factor of order (R/L)² above R.
We sum both regimes by telescoping L^β / (1 + (L/R)^β) at dyadic scales.
This function stays below R^β, including when R is not a power of two.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint
namespace Gradient

/-- A finite set in a disk of radius 2L fits into a square with at most
5L lattice sites on each side. -/
private lemma count {L : ℝ} (hL : 1 ≤ L) (s : Finset Mode)
    (hs : ∀ k ∈ s, radius k < 2 * L) : (s.card : ℝ) ≤ (5 * L)^2 := by
  let n := ⌊2 * L⌋
  let I := Finset.Icc (-n) n
  have hn : 0 ≤ n := Int.le_floor.mpr (by rw [Int.cast_zero]; linarith)
  have hi : (I.card : ℤ) = n + 1 - -n := Int.card_Icc_of_le (-n) n (by omega)
  have hc : (I.card : ℝ) ≤ 5 * L := by
    have hcast : (I.card : ℝ) = (n : ℝ) + 1 - -(n : ℝ) := by exact_mod_cast hi
    have hnf : (n : ℝ) ≤ 2 * L := Int.floor_le _
    linarith
  have hmem (z : ℤ) (hz : |(z : ℝ)| ≤ 2 * L) : z ∈ I := by
    have hz' : |z| ≤ n := Int.le_floor.mpr (by simpa using hz)
    exact Finset.mem_Icc.mpr (abs_le.mp hz')
  have hsub : s ⊆ I ×ˢ I := by
    intro k hk
    exact Finset.mem_product.mpr
      ⟨hmem _ ((abs_fst_le_radius k).trans (hs k hk).le),
       hmem _ ((abs_snd_le_radius k).trans (hs k hk).le)⟩
  calc
    _ ≤ ((I ×ˢ I).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (I.card : ℝ)^2 := by rw [Finset.card_product, Nat.cast_mul, sq]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2

private lemma sum_le {L W : ℝ} (hL : 1 ≤ L) (s : Finset Mode)
    (hs : ∀ k ∈ s, radius k < 2 * L) (g : Mode → ℝ) (hW : 0 ≤ W)
    (hg : ∑ k ∈ s, g k ^ 2 ≤ W^2) : ∑ k ∈ s, g k ≤ 5 * L * W := by
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity, count hL s hs⟩)
    (Real.sqrt_le_iff.mpr ⟨hW, hg⟩) (Real.sqrt_nonneg _) (by positivity))

private def pot (β R L : ℝ) : ℝ := L^β / (1 + (L/R)^β)
private def den (β R L : ℝ) : ℝ := (1 + (L/R)^β) * (1 + (2:ℝ)^β * (L/R)^β)

private lemma pot_le {β R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    pot β R L ≤ R^β := by
  unfold pot
  apply (div_le_iff₀ (by positivity)).mpr
  rw [Real.div_rpow hL.le hR.le, mul_add, mul_one, mul_div_cancel₀ _ (by positivity : R^β ≠ 0)]
  exact le_add_of_nonneg_left (by positivity)

private lemma pot_step {β R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    pot β R (2*L) - pot β R L = ((2:ℝ)^β - 1) * L^β / den β R L := by
  unfold pot den
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL.le, mul_div_assoc 2 L R,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hL.le hR.le)]
  field_simp
  ring

private lemma rpow_two_le {β : ℝ} (hu : β ≤ 1) : (2 : ℝ)^β ≤ 2 := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu

/-- Multiplication by the denominator of the telescoping difference
compensates for the decay of the kernel above R. -/
private lemma annulus_kernel {β R L : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hR : 0 < R) (hL : 0 < L) (k : Mode) (hl : L ≤ radius k)
    (hr : radius k < 2 * L) : den β R L * kernel R k ≤ 12 * L := by
  have hn : 0 < L/R := div_pos hL hR
  have h₂ := rpow_two_le hu
  rcases le_total L R with h|h
  · have hpow := Real.rpow_le_one hn.le ((div_le_one hR).mpr h) hb.le
    have hd : den β R L ≤ 2 * 3 := by
      unfold den
      apply mul_le_mul _ _ (by positivity) (by norm_num)
      · linarith
      · linarith only [mul_le_mul h₂ hpow (by positivity : (0 : ℝ) ≤ (L/R)^β)
          (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul hd ((kernel_le _ _).trans hr.le)
      (kernel_nonneg _ _) (by norm_num)).trans_eq (by ring)
  · have hq := (one_le_div hR).mpr h
    have hpow : (L/R)^β ≤ L/R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq hu
    have hd : den β R L ≤ 2 * (L/R) * (3 * (L/R)) := by
      unfold den
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · linarith
      · linarith only [hq, mul_le_mul h₂ hpow (by positivity : (0 : ℝ) ≤ (L/R)^β)
          (by norm_num : (0 : ℝ) ≤ 2)]
    have hk : kernel R k ≤ R^2/L := (min_le_right _ _).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hL hl)
    calc
      _ ≤ 2 * (L/R) * (3 * (L/R)) * (R^2/L) :=
        mul_le_mul hd hk (kernel_nonneg _ _) (by positivity)
      _ = 6 * L := by field_simp; ring
      _ ≤ 12 * L := by linarith

private lemma low {a : Field} (ha : Rapid a) (R : ℝ) {L : ℝ} (hL : 1 ≤ L) (s : Finset Mode)
    (hs : ∀ k ∈ s, radius k < 2 * L) :
    ∑ k ∈ s, kernel R k * ‖a k‖ ≤ 10 * L^2 * Real.sqrt (mass a) := by
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have hm : Summable (fun k => 1 * ‖a k‖^2) :=
    ha.energy_series (m := 0) (w := fun _ => 1) (fun _ => by simp [weight])
  have hs' : ∑ k ∈ s, ‖a k‖^2 ≤ Real.sqrt (mass a)^2 := by
    have hp : 0 ≤ mass a := tsum_nonneg (fun k => mul_nonneg zero_le_one (sq_nonneg _))
    rw [Real.sq_sqrt hp]
    simpa only [mass, energy, one_mul] using hm.sum_le_tsum s
      (fun _ _ => mul_nonneg zero_le_one (sq_nonneg _))
  calc
    _ ≤ 2 * L * ∑ k ∈ s, ‖a k‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k hk =>
        mul_le_mul_of_nonneg_right ((kernel_le R k).trans (hs _ hk).le) (norm_nonneg _))
    _ ≤ 2 * L * (5 * L * Real.sqrt (mass a)) :=
      mul_le_mul_of_nonneg_left
        (sum_le hL s hs (fun k => ‖a k‖)
          (Real.sqrt_nonneg _) hs') (by positivity)
    _ = _ := by ring

private lemma shell_mass {β B L : ℝ} (hB : 0 ≤ B) (hL : 2 ≤ L)
    {a : Field} (ha : Rapid a) (he : Y L a ≤ level β B L) (s : Finset Mode)
    (hl : ∀ k ∈ s, L ≤ radius k) (hr : ∀ k ∈ s, radius k < 2 * L) :
    L^5 * ∑ k ∈ s, ‖a k‖ ≤ 2 * (5 * L * (B * L^3 * L^β)) := by
  have h0 : 0 < L := by linarith
  have hsum : Summable (fun k => cap L k ^ 2 * ‖a k‖^2) := by
    apply ha.energy_series (m := 10) (w := fun k => cap L k ^ 2)
    intro k
    rw [abs_of_nonneg (sq_nonneg _)]
    have hc := pow_le_pow_left₀ (cap_nonneg L k) (cap_le L k) 2
    exact hc.trans_eq (by unfold weight; ring)
  have hs : ∑ k ∈ s, (cap L k * ‖a k‖)^2 ≤ (B * L^3 * L^β)^2 := by
    simp only [mul_pow]
    unfold level at he
    simp only [mul_pow] at he
    exact (hsum.sum_le_tsum s (fun _ _ => by positivity)).trans he
  calc
    _ ≤ 2 * ∑ k ∈ s, cap L k * ‖a k‖ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have h := hl k hk
      have hf := cap_floor hL (by linarith : 1 < radius k)
      rw [min_eq_right h] at hf
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le (by linarith : 1 ≤ L) s hr (fun k => cap L k * ‖a k‖)
        (by positivity : 0 ≤ B * L^3 * L^β) hs) (by norm_num)

private lemma shell_estimate {β B R L : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hB : 0 ≤ B) (hR : 0 < R) (hL : 2 ≤ L) {a : Field} (ha : Rapid a)
    (he : Y L a ≤ level β B L) (s : Finset Mode)
    (hl : ∀ k ∈ s, L ≤ radius k) (hr : ∀ k ∈ s, radius k < 2 * L) :
    ∑ k ∈ s, kernel R k * ‖a k‖ ≤
      120 / ((2:ℝ)^β - 1) * B * (pot β R (2*L) - pot β R L) := by
  have h0 : 0 < L := by linarith
  have hd : 0 < den β R L := by unfold den; positivity
  have hc : 0 < (2:ℝ)^β - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb)
  rw [pot_step hR h0]
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos h0 5) hd)
  calc
    _ = L^5 * ∑ k ∈ s, den β R L * kernel R k * ‖a k‖ := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ L^5 * (12 * L * ∑ k ∈ s, ‖a k‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right
        (annulus_kernel hb hu hR h0 k (hl _ hk) (hr _ hk)) (norm_nonneg _))
    _ = 12 * L * (L^5 * ∑ k ∈ s, ‖a k‖) := by ring
    _ ≤ 12 * L * (2 * (5 * L * (B * L^3 * L^β))) :=
      mul_le_mul_of_nonneg_left (shell_mass hB hL ha he s hl hr) (by positivity)
    _ = _ := by field_simp; ring

private lemma partial_sums {β B R : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hB : 0 ≤ B) (hR : 0 < R) {a : Field} (ha : Rapid a) (i : ℕ)
    (he : ∀ l, i < l → Y (scale l) a ≤ level β B (scale l))
    (j : ℕ) (s : Finset Mode) (hs : ∀ k ∈ s, radius k < scale (i+j+1)) :
    ∑ k ∈ s, kernel R k * ‖a k‖ ≤ 10 * (scale i)^2 * Real.sqrt (mass a)
      + 120 / ((2:ℝ)^β - 1) * B * pot β R (scale (i+j+1)) := by
  induction j generalizing s with
  | zero =>
    have hc : 0 < (2:ℝ)^β - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb)
    have h0 := low ha R (scale_ge i) s (by simpa only [Nat.add_zero, scale_succ] using hs)
    refine h0.trans (le_add_of_nonneg_right ?_)
    unfold pot scale
    positivity
  | succ j ih =>
    have hL : 2 ≤ scale (i+j+1) := by
      rw [scale_succ]
      linarith only [scale_ge (i+j)]
    have hsmall := ih (s.filter (fun k => radius k < scale (i+j+1)))
      (fun _ hk => (Finset.mem_filter.mp hk).2)
    have hbig := shell_estimate hb hu hB hR hL ha (he (i+j+1) (by omega))
      (s.filter (fun k => ¬ radius k < scale (i+j+1)))
      (fun _ hk => le_of_not_gt (Finset.mem_filter.mp hk).2)
      (fun k hk => by
        have h := hs k (Finset.mem_filter.mp hk).1
        rw [scale_succ] at h
        exact h)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k => radius k < scale (i+j+1)),
      ← Nat.add_assoc i j 1, scale_succ (i+j+1)]
    exact (add_le_add hsmall hbig).trans_eq (by ring)

/-- An envelope restricted to the high frequencies has an additive cost
controlled by the mass and the location of the cutoff. -/
theorem bound_tail {β B R : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hB : 0 ≤ B)
    {a : Field} (ha : Rapid a) (i : ℕ)
    (he : ∀ l, i < l → Y (scale l) a ≤ level β B (scale l)) (hR : 0 < R) :
    grad R a ≤ 10 * (scale i)^2 * Real.sqrt (mass a) + 120 / ((2:ℝ)^β - 1) * B * R^β := by
  have hc : 0 < (2:ℝ)^β - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb)
  have hs : Summable (fun k => kernel R k * ‖a k‖) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (kernel_nonneg R k) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (kernel_le R k) (norm_nonneg _)) ha.summable_radius
  apply hs.tsum_le_of_sum_le
  intro s
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ k ∈ s, radius k) (by norm_num : (1:ℝ) < 2)
  have hL : 0 < scale (i+j+1) := zero_lt_one.trans_le (scale_ge _)
  have hsub (k : Mode) (hk : k ∈ s) : radius k < scale (i+j+1) := by
    have hu' : radius k ≤ ∑ i ∈ s, radius i :=
      Finset.single_le_sum (fun i _ => radius_nonneg i) hk
    change (∑ i ∈ s, radius i) < scale j at hj
    have hj' : scale j ≤ scale (i+j+1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j ≤ i+j+1)
    exact hu'.trans_lt (hj.trans_le hj')
  exact (partial_sums hb hu hB hR ha i he j s hsub).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pot_le hR hL) (by positivity)))

/-- An explicit estimate valid for any positive real cutoff R.
The only singular dependence on β is the displayed factor at β = 0. -/
theorem bound {β B R : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hB : 0 ≤ B)
    {a : Field} (ha : Rapid a) (he : Envelope β B a) (hR : 0 < R) :
    grad R a ≤ 10 * Real.sqrt (mass a) + 120 / ((2:ℝ)^β - 1) * B * R^β := by
  simpa [scale] using bound_tail hb hu hB ha 0 (fun j _ => he j) hR

end Gradient

theorem grad_of_envelope {β : ℝ} (hb : 0 < β) (hu : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ a : Field, Datum a → Envelope β B a →
      ∀ R : ℝ, 1 ≤ R → grad R a ≤ C * (Real.sqrt (mass a) + B * R^β) := by
  have hp : 0 < (2:ℝ)^β - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb)
  have hc : 10 ≤ 120 / ((2:ℝ)^β - 1) := by
    rw [le_div_iff₀ hp]
    linarith only [Gradient.rpow_two_le hu.le]
  refine ⟨_, lt_of_lt_of_le (by norm_num : (0:ℝ) < 10) hc, ?_⟩
  intro B hB a ha he R hR
  refine (Gradient.bound hb hu.le hB.le ha.2 he (zero_lt_one.trans_le hR)).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) le_rfl

end DSQG.Endpoint
