/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Gradient control on a terminal segment of the cutoff ladder

The lift at M controls the contribution from M/2 < |k| ≤ M. At the
smallest cutoff the same estimate covers the whole first lattice shell.
We sum these bounds by descending induction on the observation index.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder.Frame
open Cascade Cascade.Wide

private theorem inverse_step {x : ℝ} (hx : 16 ≤ x) :
    1 / (x + 1)^3 + 1 / x^4 ≤ 1 / x^3 := by
  have hp : 0 < x := by linarith
  have h₂ : x + 1 ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  have h₃ : x^2 ≤ x^3 := pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide)
  field_simp
  linarith only [h₂,h₃]

private theorem budget_step {δ : ℝ} (hd : 0 < δ) (i : ℕ) :
    budget δ (i+1) + 131072 * (δ / base i ^ 4) ≤ budget δ i := by
  have hx : 16 ≤ base i := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have he : base (i+1) = base i + 1 := by
    unfold base
    rw [Nat.cast_succ]
    ring
  calc
    _ ≤ budget δ (i+1) + 1048576 * (δ / base i ^ 4) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    _ = 1048576 * δ * (1 / (base i+1)^3 + 1 / base i^4) := by
      rw [budget, he]
      ring
    _ ≤ 1048576 * δ * (1 / base i^3) :=
      mul_le_mul_of_nonneg_left (inverse_step hx) (by positivity)
    _ = _ := by rw [budget]; ring

private theorem lift_bound (p : Frame) {δ : ℝ} (hd : 0 < δ) {i : ℕ} {b : Field}
    (ha : Rapid b) (hh : Z5 (p.M i) b / p.K^2 ≤ bar δ i) :
    grad (p.M i) (lift (p.M i) b) ≤ 64 * (p.M i * (δ / base i^4 * p.K)) := by
  have hk := p.K_pos
  have hm := p.M_pos i
  have hg := Floor.grad_U (rapid_lift ha (p.M_ge i)) (p.M_ge i)
  rw [U_lift (p.M_ge i), U5] at hg
  have hh' := (div_le_iff₀ (sq_pos_of_pos hk)).mp hh
  have hs : p.M i * (p.M i * Z5 (p.M i) b) ≤ (p.M i * (δ / base i^4 * p.K))^2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh' hm.le) hm.le).trans_eq
      (by rw [bar]; ring)
  exact hg.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩)
    (by norm_num))

private theorem band_bound (p : Frame) {δ : ℝ} (hd : 0 < δ) {i : ℕ} (hi : i < p.J)
    {b : Field} (ha : Rapid b) (hh : Z5 (p.M i) b / p.K^2 ≤ bar δ i) :
    1024 * grad (p.M i) b / p.K ≤
      1024 * grad (p.M (i+1)) b / p.K + 131072 * (δ / base i^4) := by
  have hg := p.lift_bound hd ha hh
  have hk := p.K_pos
  have hm := p.M_pos (i+1)
  rw [p.M_step hi] at hg ⊢
  have hinc := (grad_band ha (p.M_ge (i+1))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity)))
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinc (by norm_num : (0:ℝ) ≤ 1024)) hk.le).trans_eq ?_
  field_simp
  ring

theorem grad_bound (p : Frame) {δ : ℝ} (hd : 0 < δ) {i : ℕ} (hi : i ≤ p.J)
    {b : Field} (ha : Rapid b)
    (hh : ∀ j ∈ Set.Icc i p.J, Z5 (p.M j) b / p.K^2 ≤ bar δ j) :
    1024 * grad (p.M i) b / p.K ≤ budget δ i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have hk := p.K_pos
    have hg := p.lift_bound hd ha (hh p.J ⟨le_rfl, le_rfl⟩)
    rw [p.M_last] at hg ⊢
    have h₀ : 1024 * grad 1 b / p.K ≤ 65536 * (δ / base p.J^4) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((grad_initial ha).trans hg) (by norm_num : (0:ℝ) ≤ 1024)) hk.le).trans_eq ?_
      field_simp
      ring
    have h₁ : 0 ≤ budget δ (p.J+1) := by unfold budget base; positivity
    exact h₀.trans ((mul_le_mul_of_nonneg_right (by norm_num : (65536:ℝ) ≤ 131072)
      (by positivity)).trans ((le_add_of_nonneg_left h₁).trans (budget_step hd p.J)))
  | of_succ i hi ih =>
    have hlow := ih (fun j hj => hh j ⟨Nat.le_of_succ_le hj.1, hj.2⟩)
    exact (p.band_bound hd hi ha (hh i ⟨le_rfl, hi.le⟩)).trans
      ((add_le_add hlow le_rfl).trans (budget_step hd i))

theorem rate_bound (p : Frame) {δ : ℝ} (hd : 0 < δ) {i : ℕ} (hi : i ≤ p.J)
    {z : ℝ} (hz : z ∈ Set.Icc 0 p.top) (hh : p.holds δ i z) :
    p.rate i z ≤ budget δ i :=
  p.grad_bound hd hi (p.path_datum hz).2 hh

end DSQG.Ladder.Frame
