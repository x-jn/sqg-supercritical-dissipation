/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideBasic

/-!
# Scales for the fifth-order pair

A freely chosen parameter K starts the induction at radius one.
For large radii the second summand of the clock dominates. Both summands
increase at a fixed geometric rate depending only on the exponent.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Endpoint (scale scale_ge scale_succ)
open Set Filter
open scoped Topology

def gap (β : ℝ) := 1 - ((2:ℝ)^(β/2))⁻¹

def slack (β : ℝ) := gap β / 2^32

def span (β : ℝ) := 1024 / gap β

variable {β ν K M N : ℝ}

theorem gap_pos (hb : 0 < β) : 0 < gap β :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (half_pos hb)))

theorem gap_le (β : ℝ) : gap β ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))

theorem slack_pos (hb : 0 < β) : 0 < slack β := div_pos (gap_pos hb) (by norm_num)

theorem slack_le (hb : 0 < β) : 33554432 * slack β ≤ gap β := by
  unfold slack
  linarith only [gap_pos hb]

theorem span_pos (hb : 0 < β) : 0 < span β := div_pos (by norm_num) (gap_pos hb)

def freq {β : ℝ} (σ : Set.Ioc 0 β) (ν K M : ℝ) := ν * (K * M^(σ.val/2) + M^β)

def bound {β : ℝ} (σ : Set.Ioc 0 β) (ν K M : ℝ) := M * (slack σ.val * freq σ ν K M)^2

def width {β : ℝ} (σ : Set.Ioc 0 β) (ν K M : ℝ) := span σ.val / freq σ ν K M

theorem freq_pos (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    0 < freq σ ν K M := by unfold freq; positivity

theorem bound_pos (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    0 < bound σ ν K M :=
  mul_pos hM (pow_pos (mul_pos (slack_pos σ.property.1) (freq_pos σ hn hK hM)) _)

theorem width_pos (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    0 < width σ ν K M := div_pos (span_pos σ.property.1) (freq_pos σ hn hK hM)

theorem freq_base (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    ν * M^β ≤ freq σ ν K M :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hn.le

theorem freq_upper (σ : Set.Ioc 0 β) (hn : 0 < ν) (hM : 0 < M) (h : K ≤ M^(β-σ.val/2)) :
    freq σ ν K M ≤ 2 * ν * M^β := by
  have he : M^(β-σ.val/2) * M^(σ.val/2) = M^β := by rw [← Real.rpow_add hM,sub_add_cancel]
  unfold freq
  have h' := (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hM.le _)).trans_eq he
  linarith only [mul_le_mul_of_nonneg_left h' hn.le]

theorem freq_step (σ : Set.Ioc 0 β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    gap σ.val * freq σ ν K (2*M) + freq σ ν K M ≤ freq σ ν K (2*M) ∧
    freq σ ν K (2*M) ≤ 2 * freq σ ν K M := by
  have h1 : (2:ℝ)^(σ.val/2) ≤ 2^β :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ((half_le_self σ.property.1.le).trans σ.property.2)
  have h2 : (2:ℝ)^β ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (Real.rpow_one _)
  have h3 : (2:ℝ)^(σ.val/2) * freq σ ν K M ≤ freq σ ν K (2*M) := by
    unfold freq
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ ν * M^β by positivity)]
  constructor
  · have h4 := (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 2^(σ.val/2))).mpr h3
    unfold gap
    linarith only [h4]
  · unfold freq
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le]
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2)
      (show 0 ≤ ν * K * M^(σ.val/2) by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ ν * M^β by positivity)]

theorem bound_step (σ : Set.Ioc 0 β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    2 * bound σ ν K M ≤ bound σ ν K (2*M) ∧
    bound σ ν K (2*M) ≤ 8 * bound σ ν K M := by
  obtain ⟨h,h'⟩ := freq_step σ hu hn hK hM
  have hA := freq_pos σ hn hK hM
  have hA' := freq_pos σ hn hK (show 0 < 2*M by positivity)
  have hA'' := (le_add_of_nonneg_left (mul_nonneg (gap_pos σ.property.1).le hA'.le)).trans h
  have hx : 0 ≤ M * slack σ.val ^ 2 := by positivity
  unfold bound
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hA'' 2) hx]
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA'.le h' 2) hx]

theorem width_step (σ : Set.Ioc 0 β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) :
    width σ ν K (2*M) + 1024 / freq σ ν K M ≤ width σ ν K M := by
  have h := (freq_step σ hu hn hK hM).1
  have hA := freq_pos σ hn hK hM
  have hA' := freq_pos σ hn hK (show 0 < 2*M by positivity)
  have hg := gap_pos σ.property.1
  unfold width span
  field_simp
  linarith only [h]

theorem width_mono (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) (hM : 0 < M) (h : M ≤ N) :
    width σ ν K N ≤ width σ ν K M :=
  div_le_div_of_nonneg_left (span_pos σ.property.1).le (freq_pos σ hn hK hM)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le h (half_pos σ.property.1).le) hK.le)
      (Real.rpow_le_rpow hM.le h (σ.property.1.le.trans σ.property.2))) hn.le)

theorem offset_pos (σ : Set.Ioc 0 β) : 0 < β-σ.val/2 :=
  sub_pos.mpr ((half_lt_self σ.property.1).trans_le σ.property.2)

theorem choose_start (σ : Set.Ioc 0 β) (K : ℝ) :
  ∃ j₀ : ℕ, K ≤ (scale j₀)^(β-σ.val/2) := by
  have ht : Tendsto (fun j : ℕ => (scale j)^(β-σ.val/2)) atTop atTop :=
    (tendsto_rpow_atTop (offset_pos σ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  exact (ht.eventually (eventually_ge_atTop K)).exists

end DSQG.Cascade.Wide
