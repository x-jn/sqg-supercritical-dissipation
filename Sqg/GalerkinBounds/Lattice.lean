/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds

/-! # An elementary numerical bound for the period-2π lattice constant -/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinBounds

private def axisBound (z : ℤ) : ℝ := ((1 + |(z : ℝ)|)^2)⁻¹

private theorem axisBound_sum :
    Summable axisBound ∧ (∑' z : ℤ, axisBound z) ≤ 3 := by
  let f (n : ℕ) := axisBound (n : ℤ)
  let g (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have pointwise (n : ℕ) : f (n+1) ≤ g n - g (n+1) := by
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have h : (0 : ℝ) ≤ (n : ℝ) + 1 := hp.le
    simp only [f, g, axisBound, Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_nonneg h,
      add_comm (1 : ℝ) ((n : ℝ) + 1)]
    field_simp
    linarith
  have htail (m : ℕ) : (∑ n ∈ Finset.range m, f (n+1)) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum (fun n _ => pointwise n)) ?_
    rw [Finset.sum_range_sub']
    have h : 0 ≤ g m := by unfold g; positivity
    exact le_trans (sub_le_self _ h) (by simp [g])
  have hs : Summable (fun n => f (n+1)) :=
    summable_of_sum_range_le (fun n => by unfold f axisBound; positivity) htail
  have hb : (∑' n, f (n+1)) ≤ 1 := hs.tsum_le_of_sum_range_le htail
  have hs₁ : Summable f := (summable_nat_add_iff 1).mp hs
  have hn (n : ℕ) : axisBound (-(n+1 : ℤ)) = f (n+1) := by
    simp only [f, axisBound, Int.cast_neg, abs_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  have hs₂ : Summable (fun n : ℕ => axisBound (-(n+1 : ℤ))) :=
    hs.congr (fun n => (hn n).symm)
  refine ⟨Summable.of_nat_of_neg_add_one hs₁ hs₂, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := axisBound) hs₁ hs₂, tsum_congr hn]
  change (∑' n, f n) + (∑' n, f (n+1)) ≤ 3
  rw [hs₁.tsum_eq_zero_add]
  have hz : f 0 = 1 := by simp [f, axisBound]
  linarith only [hb, hz]

/-- A separable majorant with a telescoping one-dimensional tail. -/
theorem latticeConstant_le : latticeConstant ≤ 9 := by
  obtain ⟨hs, hb⟩ := axisBound_sum
  have hpos : 0 ≤ axisBound := fun i => inv_nonneg.mpr (sq_nonneg _)
  have hprod := hs.mul_of_nonneg hs hpos hpos
  have hle (k : Mode) : (weight 4 k)⁻¹ ≤ axisBound k.1 * axisBound k.2 := by
    rw [axisBound, axisBound, ← mul_inv]
    apply inv_anti₀ (by positivity)
    calc
      _ ≤ (1 + radius k)^2 * (1 + radius k)^2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (abs_fst_le_radius k) 1) 2)
          (pow_le_pow_left₀ (by positivity) (add_le_add_right (abs_snd_le_radius k) 1) 2)
          (sq_nonneg _) (sq_nonneg _)
      _ = weight 4 k := by unfold weight; ring
  refine le_trans (summable_inv_weight.tsum_le_tsum hle hprod) ?_
  rw [← hs.tsum_mul_tsum hs hprod]
  exact le_trans (mul_le_mul hb hb (tsum_nonneg hpos) (by norm_num)) (by norm_num)

theorem rate_three_le : rate 3 ≤ 144 := by
  have h : Real.sqrt latticeConstant ≤ 3 := (Real.sqrt_le_iff.mpr
    ⟨by norm_num, latticeConstant_le.trans (by norm_num)⟩)
  have hc : Commutator.coeff 3 = 12 := by norm_num [Commutator.coeff]
  rw [rate, hc]
  linarith only [h]

theorem duration_lower {N : ℝ} (hN : 0 < N) : (576 * N)⁻¹ ≤ duration N := by
  apply inv_anti₀ (mul_pos (mul_pos (by norm_num) (rate_pos 3)) hN)
  exact mul_le_mul_of_nonneg_right (by linarith only [rate_three_le]) hN.le

end DSQG.GalerkinBounds
