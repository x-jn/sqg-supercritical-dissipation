/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Characterization

/-! # A prescribed receding disk at a first failure -/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set

/-- This coefficient depends only on the initial mass. -/
def diskCost (M : ℝ) := 288 * (1 + Real.sqrt M)

def movingRadius (M τ : ℝ) := (Real.sqrt (diskCost M * τ))⁻¹

theorem diskCost_pos (M : ℝ) : 0 < diskCost M := by
  unfold diskCost
  positivity

theorem moving_budget (M : ℝ) {τ : ℝ} (hp : 0 < τ) (ht : τ < (diskCost M)⁻¹) :
    lowBudget (movingRadius M τ) M + 1/(4*τ) ≤ 0 + (1/2)/τ := by
  have h := diskCost_pos M
  have h1 : diskCost M * τ ≤ 1 := by
    rw [mul_comm]
    rw [← one_div] at ht
    exact (le_div_iff₀ h).mp ht.le
  have hr : 0 < Real.sqrt (diskCost M * τ) := by positivity
  have hr1 : Real.sqrt (diskCost M * τ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h1
  have hN : 1 ≤ movingRadius M τ := (one_le_inv₀ hr).mpr hr1
  have hpN := zero_lt_one.trans_le hN
  have he : movingRadius M τ ^ 2 = (diskCost M * τ)⁻¹ := by
    rw [movingRadius,inv_pow,Real.sq_sqrt (by positivity)]
  have hlow : lowBudget (movingRadius M τ) M ≤
      72 * movingRadius M τ ^ 2 * Real.sqrt M := by
    unfold lowBudget
    rw [max_eq_left hpN.le]
    calc
      _ ≤ 24 * movingRadius M τ * ((3 * movingRadius M τ) * Real.sqrt M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by linarith only [hN]) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [he] at hlow
  refine (add_le_add_left hlow _).trans ?_
  field_simp
  unfold diskCost
  linarith only

theorem moving_pulse {β ν T : ℝ} {a : Field} {f : History}
    (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {s : ℝ} (hs : s < T) :
    ∃ t ∈ Ioo (max 0 s) T, ∃ q : Mode,
      movingRadius (mass a) (T-t) < radius q ∧
      ν * radius q ^ β + 1/(4*(T-t)) < signedHigh (f t) (movingRadius (mass a) (T-t)) q ∧
      ∃ p : Mode, movingRadius (mass a) (T-t) < radius p ∧ first p q ∧
        0 < (radius (third p q) - radius q) * (wedge p q * phase (f t) p q) := by
  have hcut : T - (diskCost (mass a))⁻¹ < T :=
    sub_lt_self _ (inv_pos.mpr (diskCost_pos _))
  obtain ⟨t,ht,htest⟩ := simultaneous hf hb hu hn
    (max s (T - (diskCost (mass a))⁻¹)) (1/2) 0 (max_lt hs hcut) (by norm_num)
  obtain ⟨ht0,ht'⟩ := max_lt_iff.mp ht.1
  obtain ⟨hst,hst'⟩ := max_lt_iff.mp ht'
  have hτ := sub_pos.mpr ht.2
  obtain ⟨q,hq,_,hnq⟩ := htest (movingRadius (mass a) (T-t)) (1/(4*(T-t)))
    (by positivity) (moving_budget _ hτ (by linarith only [hst']))
  refine ⟨t,⟨max_lt ht0 hst,ht.2⟩,q,hq,hnq,?_⟩
  have hr := (state_at hf hb hu hn ⟨ht0,ht.2⟩).1.2
  have hy := radius_nonneg q
  exact forward_witness hr (lt_trans (by positivity) hnq)

end DSQG.Directed
