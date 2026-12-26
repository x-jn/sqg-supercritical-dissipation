/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Parameters
public import Sqg.Power.Basic
public import Sqg.Power.Flux
public import Sqg.Power.Gradient
public import Sqg.Cascade.Comparison

/-! # Low modes and the common interval at the first cutoff -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set

variable {β ν M N S t : ℝ} {a : Field} {f : History}

theorem upper_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hN : 1 ≤ N) (ht : t ∈ Ioo 0 S) {A : ℝ} (hA : 1024 * Cascade.grad N (f t) ≤ A) :
    ∃ d, HasDerivAt (fun r => Y β N (f r)) d t ∧
      d ≤ A * Y β N (f t) - 2 * ν * D β N (f t) := by
  refine ⟨_,Y_deriv hf hb hu hN ht,?_⟩
  have hc := (le_abs_self _).trans (flux_bound hb hu hN (Or.inl rfl)
    (hf.datum_at (Ioo_subset_Icc_self ht)))
  change Cascade.F (w β N) (f t) ≤ 512 * Cascade.grad N (f t) * Y β N (f t) at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hA (Y_nonneg (β := β) hN (f t))]

theorem small_drift (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hN : 0 < N) (hM : 1 ≤ M) (hle : M ≤ 2*N) (hy : Y β M a ≤ 16 * level β ν N) :
    1024 * Cascade.grad M a ≤ ν / (16 * width β) * N^β := by
  have hM' := zero_lt_one.trans_le hM
  have hp := Real.rpow_pos_of_pos hN β
  have hs := size_pos hb hn
  have hg := gap_pos hb
  have hl : M^β ≤ 2 * N^β := by
    refine (Real.rpow_le_rpow hM'.le hle hb.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hN.le]
    exact mul_le_mul_of_nonneg_right (two_bound hu) hp.le
  have hz : U β M a ≤ 16 * level β ν N := (Z_le ha hb hu hM).trans hy
  have hx : Real.sqrt (M^β * U β M a) ≤ 8 * size β ν * N^β := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    refine (mul_le_mul hl hz ?_ ?_).trans ?_
    · exact mul_nonneg hM'.le (Z_nonneg (β := β) hM a)
    · positivity
    · unfold level
      nlinarith only [sq_nonneg (size β ν * N^β)]
  calc
    _ ≤ 1024 * (64 / gap β * Real.sqrt (M^β * U β M a)) :=
      mul_le_mul_of_nonneg_left (grad_bound hb hu hM ha) (by norm_num)
    _ ≤ 1024 * (64 / gap β * (8 * size β ν * N^β)) := by gcongr
    _ = (1024 * (64/gap β) * (8 * size β ν)) * N^β := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (growth_cost hb hu hn) hp.le

theorem first_cutoff (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hN : 1 ≤ N) (hy : Y β N a ≤ level β ν N / 2)
    (hs : ν * N^β * S ≤ 2 * width β) : Y β N (f S) ≤ level β ν N := by
  have hp := zero_lt_one.trans_le hN
  have hk := level_pos hb hn hp
  have hw := width_pos hb
  let v := ν / (8 * width β) * N^β * level β ν N
  apply Cascade.short_growth hf.pos (Y_cont hf hb hu hN) (v := v) (by unfold v; positivity)
  · rw [hf.initial]
    unfold v
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs hk.le,
      mul_le_mul_of_nonneg_left hy hw.le, mul_pos hw hk]
  intro t ht htt
  have hd := hf.datum_at (Ioo_subset_Icc_self ht)
  have hg := small_drift hd.2 hb hu hn hp hN (by linarith only [hp])
    (by linarith only [htt,hk])
  obtain ⟨d,hd',h⟩ := upper_deriv hf hb hu hN ht hg
  refine ⟨d,hd',?_⟩
  unfold v
  have hc : 0 < ν / (16 * width β) * N^β := by positivity
  rw [show ν / (8 * width β) = 2 * (ν / (16 * width β)) by ring]
  linarith only [h,mul_le_mul_of_nonneg_left htt hc.le, mul_pos hc hk,
    mul_nonneg hn.le (D_nonneg (β := β) hN (f t))]

end DSQG.Power
