/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideFloor

/-!
# A moving observation window on a smooth forward orbit

Index zero corresponds to the largest radius. The variable z measures
elapsed time backwards from a regular observation. The functions below
only sample the given solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder
open Set Cascade Cascade.Wide
open Endpoint (scale scale_ge scale_succ)

def base (i : ℕ) : ℝ := (i : ℝ) + 16

def bar (δ : ℝ) (i : ℕ) := (δ / base i ^ 4)^2

def fee (i : ℕ) := 1 / (1024 * base i ^ 2)

def budget (δ : ℝ) (i : ℕ) := 1048576 * δ / base i ^ 3

def unitCost (β : ℝ) := 2 * ((degree β + 3 : ℝ) ^ β⁻¹)

def ratio (β : ℝ) (i : ℕ) := 64 * unitCost β * Real.exp (1 / base i)

def charge (β : ℝ) := (1 + 2 * (ratio β 0 * Real.exp (2 * span β)) ^ β) * span β

def small (β δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ slack β ∧ 2^40 * δ * span β * Real.exp (2 * span β) ≤ 1

def margin (ε : ℝ) (i : ℕ) := ε / base i ^ 10

structure Frame where
  β : ℝ
  ν : ℝ
  T : ℝ
  t : ℝ
  a : Field
  f : History
  J : ℕ
  hf : FiniteMaximal β ν a f T
  hb : 0 < β
  hu : β ≤ 1
  hn : 0 < ν
  ht : t ∈ Ico (T/2) T
  clock : ν * (scale J)^β * (T-t) ≤ 1
  room : span β + J + 1 < ν * (scale J)^β * t

namespace Frame

variable (p : Frame)

def N := scale p.J
def K := p.ν * p.N^p.β
def M (i : ℕ) := scale (p.J-i)
def time (z : ℝ) := p.t - z/p.K
def path (z : ℝ) := p.f (p.time z)
def h (i : ℕ) (z : ℝ) := Z5 (p.M i) (p.path z) / p.K^2
def y (i : ℕ) (z : ℝ) := Y5 (p.M i) (p.path z) / (p.K^2 * p.N)
def rate (i : ℕ) (z : ℝ) := 1024 * grad (p.M i) (p.path z) / p.K
def diff (i : ℕ) (z : ℝ) := p.h (i+1) z - p.h i z / 32
def top := span p.β + p.J + 1
def holds (δ : ℝ) (m : ℕ) (z : ℝ) := ∀ i ∈ Icc m p.J, p.h i z ≤ bar δ i

theorem N_ge : 1 ≤ p.N := scale_ge _
theorem N_pos : 0 < p.N := zero_lt_one.trans_le p.N_ge
theorem K_pos : 0 < p.K := mul_pos p.hn (Real.rpow_pos_of_pos p.N_pos _)
theorem M_ge (i : ℕ) : 1 ≤ p.M i := scale_ge _
theorem M_pos (i : ℕ) : 0 < p.M i := zero_lt_one.trans_le (p.M_ge i)
theorem M_le (i : ℕ) : p.M i ≤ p.N :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le p.J i)
@[simp] theorem M_zero : p.M 0 = p.N := by simp [M,N]
@[simp] theorem M_last : p.M p.J = 1 := by simp [M,scale]
theorem M_step {i : ℕ} (hi : i < p.J) : p.M i = 2*p.M (i+1) := by
  unfold M
  conv_lhs => rw [show p.J - i = p.J - (i+1) + 1 by omega,scale_succ]
@[simp] theorem time_zero : p.time 0 = p.t := by simp [time]
@[simp] theorem path_zero : p.path 0 = p.f p.t := by simp [path]

theorem time_mem {z : ℝ} (hz : z ∈ Icc 0 p.top) : p.time z ∈ Ioo 0 p.T := by
  have h : z < p.K * p.t := hz.2.trans_lt p.room
  exact ⟨sub_pos.mpr ((div_lt_iff₀' p.K_pos).mpr h),
    (sub_le_self _ (div_nonneg hz.1 p.K_pos.le)).trans_lt p.ht.2⟩

theorem path_datum {z : ℝ} (hz : z ∈ Icc 0 p.top) : Datum (p.path z) := by
  have ht := p.time_mem hz
  exact (p.hf.2.1 _ ht.1 ht.2).datum_at (right_mem_Icc.mpr ht.1.le)

theorem h_nn (i : ℕ) (z : ℝ) : 0 ≤ p.h i z :=
  div_nonneg (Z5_nonneg (p.M_ge i) _) (sq_nonneg _)

theorem h_cont (i : ℕ) : ContinuousOn (p.h i) (Icc 0 p.top) := by
  have ht := p.ht
  have hs := p.hf.2.1 p.t ((half_pos p.hf.1).trans_le ht.1) ht.2
  have hc : Continuous p.time := by unfold time; fun_prop
  exact ((Z5_cont hs p.hb p.hu (p.M_ge i)).comp hc.continuousOn
    (show MapsTo p.time (Icc 0 p.top) (Icc 0 p.t) from
      fun _ hz => ⟨(p.time_mem hz).1.le,
          sub_le_self _ (div_nonneg hz.1 p.K_pos.le)⟩)).div_const _

end Frame
end DSQG.Ladder
