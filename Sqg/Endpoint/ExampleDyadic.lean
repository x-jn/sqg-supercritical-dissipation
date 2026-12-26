/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.ExampleSeparation
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform envelope estimates for several dyadic modes

For a cutoff at scale j the contributions from frequencies below it are
summed using growth of the level. The remaining terms are summed using
decay of the squared amplitude. Both bounds are independent of the number
of frequencies present.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.Waves

variable {β B : ℝ} {i j : ℕ} {s : Finset ℕ}

def freq (i : ℕ) : ℤ := (2 : ℤ)^i

theorem freq_strict : StrictMono freq := pow_right_strictMono₀ (by norm_num)

@[simp] theorem freq_cast (i : ℕ) : (freq i : ℝ) = scale i := by simp [freq,scale]

def power (β B : ℝ) (i : ℕ) : ℝ := height β B (scale i) ^ 2

theorem power_nonneg (β B : ℝ) (i : ℕ) : 0 ≤ power β B i := sq_nonneg _

theorem power_level (β B : ℝ) (i : ℕ) :
    level β B (scale i) = 64 * scale i^10 * power β B i := by
  rw [level, power, ← height_scale β B (zero_lt_one.trans_le (scale_ge i))]
  ring

theorem power_ratio (hu : β ≤ 1) (hB : 0 < B) (i : ℕ) :
    4 * power β B (i+1) ≤ power β B i := by
  have hx := zero_lt_one.trans_le (scale_ge i)
  have hp := height_pos (β := β) hB (zero_lt_one.trans_le (scale_ge (i+1)))
  have h : 2 * height β B (scale (i+1)) ≤ height β B (scale i) := by
    rw [height_eq β B (zero_lt_one.trans_le (scale_ge (i+1))), height_eq β B hx,
      scale_succ, Real.mul_rpow (by norm_num) hx.le]
    have hh : (2:ℝ)^(β-2) ≤ 1/2 := by
      simpa [Real.rpow_neg_one,one_div] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (show β - 2 ≤ -1 by linarith)
    linarith only [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ B * scale i^(β-2) by positivity)]
  unfold power
  linarith only [pow_le_pow_left₀ (by positivity) h 2]

private theorem power_interval (hu : β ≤ 1) (hB : 0 < B) (i r : ℕ) :
    ∑ j ∈ Finset.Ico i (i+r), power β B j ≤ 2 * power β B i - 2 * power β B (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right i r)]
    linarith only [ih, power_ratio hu hB (i+r), power_nonneg β B (i+r+1)]

theorem power_sum (hu : β ≤ 1) (hB : 0 < B) (hs : ∀ j ∈ s, i ≤ j) :
    ∑ j ∈ s, power β B j ≤ 2 * power β B i := by
  let r := s.sup id + 1
  have hsub : s ⊆ Finset.Ico i (i+r) := by
    intro j hj
    have h : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_Ico.mpr ⟨hs j hj, by unfold r; omega⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => power_nonneg β B j)).trans
    ((power_interval hu hB i r).trans (sub_le_self _ (by
      have := power_nonneg β B (i+r)
      positivity)))

private theorem level_range (hb : 0 < β) (hB : 0 < B) (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), level β B (scale i) ≤ 2 * level β B (scale j) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith only [level_pos (β := β) hB (zero_lt_one.trans_le (scale_ge 0))]
  | succ j ih =>
    rw [Finset.sum_range_succ, scale_succ]
    linarith only [ih, level_grows hb hB (scale_ge j),
      level_pos (β := β) hB (zero_lt_one.trans_le (scale_ge j))]

private theorem level_sum (hb : 0 < β) (hB : 0 < B) (hs : ∀ i ∈ s, i ≤ j) :
    ∑ i ∈ s, level β B (scale i) ≤ 2 * level β B (scale j) := by
  have hsub : s ⊆ Finset.range (j+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => (level_pos (β := β) hB (zero_lt_one.trans_le (scale_ge i))).le)).trans
    (level_range hb hB j)

private theorem Y_trunc (β B : ℝ) (hi : 2 ≤ freq i) (j : ℕ) {x : ℝ}
    (hx : min (scale i) (scale j) ≤ x) :
    Y (scale j) (wave β B 0 (freq i)) ≤ 2 * x^10 * power β B i := by
  have h1 := le_min (scale_ge i) (scale_ge j)
  have h0 := zero_le_one.trans h1
  have hcap := sub_nonneg.mpr (one_le_pow₀ (n := 5) h1)
  have h := pow_le_pow_left₀ hcap ((sub_le_self _ zero_le_one).trans
    (pow_le_pow_left₀ h0 hx 5)) 2
  rw [Y_eq β B 0 hi (scale_ge j), freq_cast, power]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (height β B (scale i)))]

private theorem Y_low_sum (hb : 0 < β) (hB : 0 < B) (hs : ∀ i ∈ s, 2 ≤ freq i)
    (hl : ∀ i ∈ s, i ≤ j) :
    32 * (∑ i ∈ s, Y (scale j) (wave β B 0 (freq i))) ≤ 2 * level β B (scale j) := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (level_sum hb hB hl)
  refine Finset.sum_le_sum fun i hi => ?_
  rw [power_level]
  linarith only [Y_trunc β B (hs i hi) j (min_le_left _ _)]

private theorem Y_high_sum (hu : β ≤ 1) (hB : 0 < B) (hs : ∀ i ∈ s, 2 ≤ freq i)
    (hh : ∀ i ∈ s, j ≤ i) :
    32 * (∑ i ∈ s, Y (scale j) (wave β B 0 (freq i))) ≤ 2 * level β B (scale j) := by
  have h :
      ∑ i ∈ s, Y (scale j) (wave β B 0 (freq i)) ≤
        2 * scale j^10 * (2 * power β B j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (power_sum hu hB hh)
      (show 0 ≤ 2 * scale j^10 by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Y_trunc β B (hs i hi) j (min_le_right _ _)
  rw [power_level]
  linarith only [h]

theorem Y_sum (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B)
    (hs : ∀ i ∈ s, 2 ≤ freq i) (j : ℕ) :
    32 * (∑ i ∈ s, Y (scale j) (wave β B 0 (freq i))) ≤ 4 * level β B (scale j) := by
  have hl := Y_low_sum (s := s.filter (fun i => i ≤ j)) (j := j) hb hB
    (fun i hi => hs i (Finset.mem_filter.mp hi).1) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hh := Y_high_sum (s := s.filter (fun i => ¬ i ≤ j)) (j := j) hu hB
    (fun i hi => hs i (Finset.mem_filter.mp hi).1)
    (fun _ hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i ≤ j)]
  linarith only [hl,hh]

end DSQG.Endpoint.Waves
