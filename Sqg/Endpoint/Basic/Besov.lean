/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Basic

/-!
# Comparison with the sharp Fourier annuli for the critical Besov norm

Above the unit shell the critical condition is a uniform bound on
R^(2−β) times the ℓ² norm on R < |k| ≤ 2R. The formulation with finite
subsets avoids conventions for suprema and nonconvergent series.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.Dyadic

/-- Squared annular bounds with negative powers moved to the other side.
The first shell and constant mode are excluded. -/
def Blocks (β B : ℝ) (a : Field) : Prop :=
  ∀ j : ℕ, ∀ s : Finset Mode,
    (∀ k ∈ s, scale j < radius k ∧ radius k ≤ scale (j+1)) →
      (scale j)^4 * (∑ k ∈ s, ‖a k‖^2) ≤ (B * (scale j)^β)^2

variable {β B R : ℝ} {a : Field}

private theorem block_iff {A : ℝ} (hR : 1 ≤ R) :
    R^10 * A ≤ level β B R ↔ R^4 * A ≤ (B * R^β)^2 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  rw [show R^10 * A = R^6 * (R^4 * A) by ring,
    show level β B R = R^6 * (B * R^β)^2 by unfold level; ring]
  exact mul_le_mul_iff_right₀ (by positivity)

private theorem level_lower (hb : 0 ≤ β) (B : ℝ) (hR : 1 ≤ R) :
    64 * level β B R ≤ level β B (2 * R) := by
  have h₂ : 1 ≤ (2:ℝ)^β := Real.one_le_rpow (by norm_num) hb
  have hq : 1 ≤ ((2:ℝ)^β)^2 := one_le_pow₀ h₂
  unfold level
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hR)]
  calc
    _ ≤ 64 * (B * R^3 * R^β)^2 * ((2:ℝ)^β)^2 :=
      le_mul_of_one_le_right (by positivity) hq
    _ = _ := by ring

private theorem level_upper (hu : β ≤ 1) (B : ℝ) (hR : 1 ≤ R) :
    level β B (2 * R) ≤ 256 * level β B R := by
  have h₂ : (2:ℝ)^β ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
  have hq := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) β) h₂ 2
  unfold level
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hR)]
  calc
    _ = 64 * (B * R^3 * R^β)^2 * ((2:ℝ)^β)^2 := by ring
    _ ≤ 64 * (B * R^3 * R^β)^2 * (2:ℝ)^2 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

private theorem cap_bottom {k : Mode} (hR : 1 ≤ R) (hk : R < radius k) :
    R^10 ≤ 4 * cap (2*R) k^2 := by
  have h := cap_floor (N := 2*R) (by linarith) (hR.trans_lt hk)
  have hp := pow_le_pow_left₀ (zero_le_one.trans hR) (le_min hk.le (by linarith : R ≤ 2*R)) 5
  have hs := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hR) 5) (hp.trans h) 2
  exact (show R^10 = (R^5)^2 by ring).trans_le (hs.trans_eq (by ring))

/-- The capped envelope implies the critical sharp-annulus estimate. -/
theorem blocks_of_envelope (hu : β ≤ 1) (ha : Rapid a) (h : Envelope β B a) :
    Blocks β (32*B) a := by
  intro j s hs
  have hR := scale_ge j
  apply (block_iff hR).mp
  have hj := h (j+1)
  rw [scale_succ] at hj
  calc
    _ ≤ 4 * ∑ k ∈ s, cap (2*scale j) k^2 * ‖a k‖^2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cap_bottom hR (hs k hk).1) (sq_nonneg _)
    _ ≤ 4 * Y (2*scale j) a :=
      mul_le_mul_of_nonneg_left ((Y_series ha _).sum_le_tsum _ fun _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    _ ≤ 4 * (256 * level β B (scale j)) :=
      mul_le_mul_of_nonneg_left (hj.trans (level_upper hu B hR)) (by norm_num)
    _ = _ := by unfold level; ring

private theorem tail_slice (hu : β ≤ 1) (h : Blocks β B a) (d j : ℕ) (s : Finset Mode)
    (hs : ∀ k ∈ s, scale j < radius k ∧ radius k ≤ scale (j+d)) :
    scale j ^ 10 * (∑ k ∈ s, ‖a k‖^2) ≤ 2 * level β B (scale j) := by
  induction d generalizing j s with
  | zero =>
    have h0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun k hk =>
      (hs k hk).1.not_ge (hs k hk).2
    rw [h0, Finset.sum_empty, mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  | succ d ih =>
    let P := fun k : Mode => radius k ≤ scale (j+1)
    have hl := h j (s.filter P) (fun k hk => by
      obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
      exact ⟨(hs k hk).1, hp⟩)
    have hm := (block_iff (β := β) (B := B) (scale_ge j)).mpr hl
    have ht := ih (j+1) (s.filter fun k => ¬P k) (fun k hk => by
      obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
      rw [show j+1+d = j+d.succ by omega]
      exact ⟨lt_of_not_ge hp, (hs k hk).2⟩)
    rw [show scale (j+1)^10 = (2 * scale j)^10 by rw [scale_succ]] at ht
    rw [← Finset.sum_filter_add_sum_filter_not s P, mul_add]
    have hlev : level β B (scale (j+1)) ≤ 256 * level β B (scale j) := by
      rw [scale_succ]
      exact level_upper hu B (scale_ge j)
    have hn : 0 ≤ level β B (scale j) := sq_nonneg _
    linarith only [ht, hm, hlev, hn]

private theorem tail (hu : β ≤ 1) (h : Blocks β B a) (j : ℕ) (s : Finset Mode)
    (hs : ∀ k ∈ s, scale j < radius k) :
    scale j ^ 10 * (∑ k ∈ s, ‖a k‖^2) ≤ 2 * level β B (scale j) := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (∑ k ∈ s, radius k) one_lt_two
  apply tail_slice hu h d
  intro k hk
  have hkd := (Finset.single_le_sum (fun i _ => radius_nonneg i) hk).trans hd.le
  exact ⟨hs _ hk, hkd.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : d ≤ j+d))⟩

private theorem cap_step {k : Mode} (hR : 1 ≤ R) (x : ℝ) :
    cap (2*R) k ^ 2 * x^2 ≤ cap R k ^ 2 * x^2 +
      (2*R)^10 * (if R < radius k then x^2 else 0) := by
  split
  · apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (pow_le_pow_left₀ (cap_nonneg _ _) (cap_le_scale (by linarith : 1 ≤ 2*R) k) 2)
      |>.trans_eq (by ring)
  · rename_i hn
    have hk := le_of_not_gt hn
    rw [mul_zero, add_zero, cap, cap, min_eq_left hk,
      min_eq_left (by linarith : radius k ≤ 2*R)]

private theorem Y_step (hu : β ≤ 1) (ha : Rapid a) (h : Blocks β B a) (j : ℕ) :
    Y (scale (j+1)) a ≤ Y (scale j) a + 2048 * level β B (scale j) := by
  rw [scale_succ]
  apply (Y_series ha _).tsum_le_of_sum_le
  intro s
  have ht := tail hu h j (s.filter fun k => scale j < radius k)
    (fun _ hk => (Finset.mem_filter.mp hk).2)
  calc
    _ ≤ ∑ k ∈ s, (cap (scale j) k ^ 2 * ‖a k‖^2 +
        (2*scale j)^10 * (if scale j < radius k then ‖a k‖^2 else 0)) :=
      Finset.sum_le_sum fun _ _ => cap_step (scale_ge j) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      apply add_le_add
      · exact (Y_series ha _).sum_le_tsum s fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · linarith only [ht]

/-- Converse with a fixed numerical constant, uniform for 0 ≤ β ≤ 1. -/
theorem envelope_of_blocks (hb : 0 ≤ β) (hu : β ≤ 1) (ha : Rapid a) (h : Blocks β B a) :
    Envelope β (6*B) a := by
  intro j
  induction j with
  | zero =>
    have hc (k : Mode) : cap (scale 0) k = 0 := by
      rw [cap, scale, pow_zero, max_eq_left (min_le_right _ _), one_pow, sub_self]
    simp only [Y, energy, hc, zero_pow (by decide : 2 ≠ 0), zero_mul, tsum_zero]
    exact sq_nonneg _
  | succ j ih =>
    refine (Y_step hu ha h j).trans ?_
    rw [scale_succ]
    have hl := level_lower hb B (scale_ge j)
    have hn : 0 ≤ level β B (scale j) := sq_nonneg _
    have h6 (x : ℝ) : level β (6*B) x = 36 * level β B x := by unfold level; ring
    rw [h6] at ih ⊢
    linarith only [ih, hl, hn]

/-- The strict smallness assumption for the comparison argument follows
from a non-strict annular bound with room to spare. -/
theorem strictEnvelope_of_blocks (hb : 0 ≤ β) (hu : β ≤ 1) (ha : Rapid a)
    (hB : 0 < B) (h : Blocks β (B/8) a) : StrictEnvelope β B a := by
  intro j
  refine (envelope_of_blocks hb hu ha h j).trans_lt ?_
  have hj : 0 < scale j := zero_lt_one.trans_le (scale_ge j)
  have hp : 0 < level β B (scale j) := by unfold level; positivity
  have hq : level β (6*(B/8)) (scale j) = 9/16 * level β B (scale j) := by
    unfold level
    ring
  linarith only [hq, hp]

end DSQG.Endpoint.Dyadic
