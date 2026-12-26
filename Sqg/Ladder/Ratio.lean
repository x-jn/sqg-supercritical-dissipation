/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs

/-!
# Quotient propagation in the observation window

Larger observation coordinates correspond to earlier physical times.
We restart the given solution at time(v) and evolve forward to time(u).
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder.Frame
open Set Cascade Cascade.Wide

private theorem ratio_iff (p : Frame) (i : ℕ) (z B : ℝ) :
    p.y i z ≤ B * p.h i z ↔ Y5 (p.M i) (p.path z) ≤ B * p.N * Z5 (p.M i) (p.path z) := by
  have hk := pow_pos p.K_pos 2
  rw [y, h, ← mul_div_assoc, div_le_iff₀ (mul_pos hk p.N_pos),
    ← mul_assoc, div_mul_cancel₀ _ hk.ne', mul_right_comm B _ p.N]

private theorem forward_bound (p : Frame) {i : ℕ} {u v A : ℝ}
    (hg : ∀ z ∈ Icc u v, p.rate i z ≤ A) :
    ∀ r ∈ Ioo 0 ((v-u)/p.K), 1024 * grad (p.M i) (p.f (r + p.time v)) ≤ A * p.K := by
  intro r hr
  have hrv := (lt_div_iff₀ p.K_pos).mp hr.2
  have hz : v - r * p.K ∈ Icc u v :=
    ⟨by linarith only [hrv], sub_le_self _ (mul_nonneg hr.1.le p.K_pos.le)⟩
  have ht : p.time (v - r * p.K) = r + p.time v := by
    unfold time
    rw [sub_div, mul_comm r p.K, mul_div_cancel_left₀ _ p.K_pos.ne']
    ring
  have hrate := hg _ hz
  rw [rate, path, ht] at hrate
  exact (div_le_iff₀ p.K_pos).mp hrate

private theorem expense (p : Frame) {R : ℝ} (hR : 1 ≤ R) (A d : ℝ) :
    (A * p.K + 2 * p.ν * (R * p.N * Real.exp (2*A*d))^p.β) * (d/p.K) =
      (A + 2 * (R * Real.exp (2*A*d))^p.β) * d := by
  have hp := mul_nonneg (zero_le_one.trans hR) (Real.exp_pos (2*A*d)).le
  rw [mul_right_comm R p.N, Real.mul_rpow hp p.N_pos.le]
  calc
    _ = (A + 2 * (R * Real.exp (2*A*d))^p.β) * ((d/p.K)*p.K) := by unfold K; ring
    _ = _ := by rw [div_mul_cancel₀ _ p.K_pos.ne']

/-- A bound on the rate transfers an upper ratio bound to the later
physical time and controls the loss in the truncated Hamiltonian. -/
theorem transport (p : Frame) {i : ℕ} {u v A R : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ p.top) (hA : 0 < A) (hR : 1 ≤ R)
    (hg : ∀ z ∈ Icc u v, p.rate i z ≤ A) (hy : p.y i v ≤ R * p.h i v) :
    p.y i u ≤ R * Real.exp (2*A*(v-u)) * p.h i u ∧
    p.h i v ≤ Real.exp ((A + 2*(R * Real.exp (2*A*(v-u)))^p.β)*(v-u)) * p.h i u := by
  have ht := p.time_mem (z := v) ⟨hu.trans huv.le, hv⟩
  have hs := div_pos (sub_pos.mpr huv) p.K_pos
  have he : (v-u)/p.K + p.time v = p.time u := by
    unfold time
    rw [sub_div]
    ring
  have hend : (v-u)/p.K < p.T - p.time v :=
    lt_sub_iff_add_lt.mpr (he.trans_lt (p.time_mem (z := u) ⟨hu, huv.le.trans hv⟩).2)
  have sol := (p.hf.restart ht).2.1 _ hs hend
  have hM := (p.M_le i).trans (le_mul_of_one_le_left p.N_pos.le hR)
  have hy' := (ratio_iff p i v R).mp hy
  have hw := wide_ratio sol p.hb p.hu p.hn (p.M_ge i) (mul_pos hA p.K_pos)
    ((p.M_pos i).trans_le hM) hM (forward_bound p hg) hy' _ (right_mem_Icc.mpr hs.le)
  have clock : 2 * (A * p.K) * ((v-u)/p.K) = 2*A*(v-u) := by
    rw [← mul_assoc (2:ℝ) A, mul_assoc (2*A), mul_div_cancel₀ _ p.K_pos.ne']
  simp only [he, clock, expense p hR A (v-u)] at hw
  constructor
  · rw [ratio_iff, mul_right_comm R _ p.N]
    exact hw.1
  · unfold h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hw.2 (sq_nonneg p.K)

end DSQG.Ladder.Frame
