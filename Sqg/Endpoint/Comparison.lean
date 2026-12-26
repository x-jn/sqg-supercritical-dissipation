/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Threshold
public import Sqg.Local

/-! # Reduction to a single contact inequality -/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint
open Filter Set Topology

variable {β ν R L A B C F X Z d : ℝ}

/-- The smaller truncation removes at most one quarter of the contact energy. -/
theorem scale_loss (hb : 0 < β) (hu : β ≤ 1) (hR : 1 ≤ R) (hB : 0 < B)
    (hh : X = level β B (2*R)) (hz : Z ≤ level β B R)
    (hlo : R^β * (X - Z) ≤ d) :
    (2 * R)^β * X ≤ 4 * d := by
  have hr := zero_lt_one.trans_le hR
  have hx : 0 < X := hh.symm ▸ level_pos hB (by positivity)
  have hg : 4 * Z ≤ X := by linarith only [level_grows hb hB hR, hh, hz]
  have hr' : (2 * R)^β ≤ 2 * R^β := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
      (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_right hr' hx.le).trans ?_
  linarith only [hlo, mul_le_mul_of_nonneg_left (show X ≤ 2 * (X-Z) by linarith only [hg, hx])
    (Real.rpow_nonneg hr.le β)]

theorem absorb (hn : 0 < ν) (hR : 0 < R) (hx : 0 < X)
    (hl : R^β * X ≤ 4 * d) (hA : 65536 * A ≤ ν * R^β) (hB : 65536 * B ≤ ν)
    (hf : F ≤ 4096 * (A * X + B * d)) :
    F < ν * d := by
  have hd : 0 < d := by linarith only [hl, mul_pos (Real.rpow_pos_of_pos hR β) hx]
  linarith only [hf, mul_le_mul_of_nonneg_right hA hx.le, mul_le_mul_of_nonneg_right hB hd.le,
    mul_le_mul_of_nonneg_left hl hn.le, mul_pos hn hd]

/-- On each compact regular interval, smoothness supplies a *finite* set of
potential first contacts, without any uniformity at a potential singularity. -/
theorem compact_tail {a : Field} {f : History} {S : ℝ} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ t ∈ Icc 0 S, sob 5 (f t) < level β B (scale j) := by
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hf.pos.le)
    (hf.sob_continuous hb hu 5)
  have he : Tendsto (fun j : ℕ => B * scale j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hB
  obtain ⟨n, hn⟩ := eventually_atTop.1 (he.eventually
    (eventually_gt_atTop (1 + |sob 5 (f t)|)))
  refine ⟨n, fun j hj u hu' => ?_⟩
  have hR : 1 ≤ scale j := one_le_pow₀ (by norm_num)
  have hR' := zero_lt_one.trans_le hR
  have hle : B * scale j ≤ B * scale j ^ 3 * scale j ^ β := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR hb.le))
    gcongr
    exact le_self_pow₀ hR (by norm_num)
  have hl : 1 + |sob 5 (f t)| < B * scale j ^ 3 * scale j ^ β := (hn j hj).trans_le hle
  refine lt_of_le_of_lt (ht hu') ?_
  change sob 5 (f t) < _
  unfold level
  linarith only [hl,le_abs_self (sob 5 (f t)),sq_nonneg (B * scale j ^ 3 * scale j ^ β - 1),
    abs_nonneg (sob 5 (f t))]

end DSQG.Endpoint
