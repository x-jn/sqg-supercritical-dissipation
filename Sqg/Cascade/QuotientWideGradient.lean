/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideLift
public import Sqg.Cascade.QuotientWideStep

/-!
# Summing low-frequency gradients over adjacent annuli
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Endpoint (scale scale_ge scale_succ)

variable {β ν M K : ℝ} {a : Field} {σ : Set.Ioc 0 β}

private theorem grad_lift (ha : Rapid a) (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K)
    (hM : 1 ≤ M) (h : U5 M a ≤ 128 * bound σ ν K M) :
    grad M (lift M a) ≤ 1024 * M * (slack σ.val * freq σ ν K M) := by
  have hg := Floor.grad_U (rapid_lift ha hM) hM
  rw [U_lift hM] at hg
  have hm := zero_lt_one.trans_le hM
  have hs := slack_pos σ.property.1
  have hf := freq_pos σ hn hK hm
  have hx : M * U5 M a ≤ (16 * M * (slack σ.val * freq σ ν K M))^2 := by
    have h' := h.trans (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 256)
      (bound_pos σ hn hK hm).le)
    unfold bound at h'
    exact (mul_le_mul_of_nonneg_left h' hm.le).trans_eq (by ring)
  have hr := (Real.sqrt_le_iff.mpr
    ⟨show 0 ≤ 16 * M * (slack σ.val * freq σ ν K M) by positivity,hx⟩)
  linarith only [hg,hr]

theorem grad_wide (ha : Rapid a) (σ : Set.Ioc 0 β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (j : ℕ) (h : ∀ i ≤ j, U5 (scale i) a ≤ 128 * bound σ ν K (scale i)) :
    16384 * grad (scale j) a ≤ freq σ ν K (scale j) := by
  induction j with
  | zero =>
    have h0 := h 0 le_rfl
    have he : scale 0 = 1 := by simp [scale]
    rw [he] at h0 ⊢
    have hr := grad_lift ha σ hn hK (le_refl 1) h0
    have hs := (slack_le σ.property.1).trans (gap_le σ)
    have hA := freq_pos σ hn hK zero_lt_one
    linarith only [grad_initial ha,hr,mul_le_mul_of_nonneg_right hs hA.le,hA]
  | succ j ih =>
    have hm := scale_ge j
    have hp := zero_lt_one.trans_le hm
    have hlow := ih (fun i hi => h i (hi.trans (Nat.le_succ _)))
    have hhigh := grad_lift ha σ hn hK (scale_ge (j+1)) (h (j+1) le_rfl)
    rw [scale_succ] at hhigh ⊢
    have hstep := grad_band ha hm
    have hinc : grad (2 * scale j) a ≤ grad (scale j) a +
        2048 * (slack σ.val * freq σ ν K (2*scale j)) := by
      refine hstep.trans (add_le_add le_rfl ?_)
      exact (mul_le_mul_of_nonneg_left hhigh
        (by positivity : 0 ≤ 1 / scale j)).trans_eq (by field_simp; ring)
    have hA := freq_pos σ hn hK (show 0 < 2*scale j by positivity)
    linarith only [hlow,hinc,(freq_step σ hu hn hK hp).1,
      mul_le_mul_of_nonneg_right (slack_le σ.property.1) hA.le]

theorem ladder (ha : Rapid a) (σ : Set.Ioc 0 β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (j : ℕ) (h : ∀ i ≤ j, U5 (scale i) a ≤ bound σ ν K (scale i)) :
    1024 * grad (scale j) a ≤ freq σ ν K (scale j) := by
  have hg := grad_wide ha σ hu hn hK j (fun i hi =>
    (h i hi).trans (le_mul_of_one_le_left (bound_pos σ hn hK
      (zero_lt_one.trans_le (scale_ge i))).le (by norm_num)))
  linarith only [hg,freq_pos σ hn hK (zero_lt_one.trans_le (scale_ge j))]

end DSQG.Cascade.Wide
