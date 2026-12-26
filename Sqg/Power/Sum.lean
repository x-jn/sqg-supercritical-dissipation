/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumCount
public import Sqg.Power.SumDivergence

/-! # Logarithmic rates at every fixed exponent -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale scale_ge)

variable {β ν A T t : ℝ} {f : History}

private theorem depth (hu : β ≤ 1) (hn : 0 < ν) (ht : t < T) (i : ℕ) :
    ∃ n : ℕ, (∀ j ∈ Finset.Ico i (i+n), ν * (scale j)^β * (T-t) ≤ 1) ∧
      Real.log (1/(T-t)) ≤ |Real.log ν| + (((i+n : ℕ):ℝ)) := by
  have hex : ∃ n : ℕ, (T-t)⁻¹ < ν * scale (i+n) := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt ((T-t)⁻¹ / ν) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,(div_lt_iff₀' hn).mp (h.trans_le
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left n i)))⟩
  let n := Nat.find hex
  refine ⟨n,?_,?_⟩
  · intro j hj
    have hmem := Finset.mem_Ico.mp hj
    have h := Nat.find_min hex (show j-i < n by omega)
    rw [Nat.add_sub_of_le hmem.1] at h
    have he : (scale j)^β ≤ scale j :=
      (Real.rpow_le_rpow_of_exponent_le (scale_ge j) hu).trans_eq (Real.rpow_one _)
    rw [← le_div_iff₀ (sub_pos.mpr ht), one_div]
    exact (mul_le_mul_of_nonneg_left he hn.le).trans (le_of_not_gt h)
  · have h : (T-t)⁻¹ < ν * scale (i+n) := Nat.find_spec hex
    have hl := Real.log_le_log (inv_pos.mpr (sub_pos.mpr ht)) h.le
    rw [Real.log_mul hn.ne' (Sum.positive _).ne', scale, Real.log_pow] at hl
    rw [one_div]
    have h₂ : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
    exact hl.trans (add_le_add (le_abs_self _)
      ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (i+n))).trans_eq (mul_one _)))

private theorem near_time (T K : ℝ) :
    ∀ᶠ t in 𝓝[<] T, K < Real.log (1/(T-t)) := by
  have hp := Real.exp_pos K
  have hv : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T - 1 / Real.exp K) T :=
    Ioo_mem_nhdsLT (sub_lt_self T (by positivity))
  filter_upwards [hv] with t ht
  rw [← Real.exp_lt_exp, Real.exp_log (by exact one_div_pos.mpr (sub_pos.mpr ht.2)),
    lt_div_iff₀' (sub_pos.mpr ht.2)]
  exact (lt_div_iff₀ hp).mp (by linarith only [ht.1])

private theorem harmonic_depth (i n : ℕ) {L z : ℝ} (hz : 0 ≤ z) (hL : 0 < L)
    (hl : L ≤ z + (((i+n : ℕ):ℝ))) (ht : 2 * (z + i) ≤ Real.log L) :
    Real.log L ≤ 2 * (Real.log (((i+n : ℕ):ℝ)+1) - Real.log ((i:ℝ)+1)) := by
  have hbound : L ≤ (z+1) * ((((i+n : ℕ):ℝ))+1) := by
    nlinarith only [hl, mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) (i+n))]
  have h := Real.log_le_log hL hbound
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h,ht, Real.log_le_sub_one_of_pos (by positivity : 0 < z+1),
    Real.log_le_sub_one_of_pos (by positivity : 0 < (i:ℝ)+1)]

/-- The constants in both rate bounds are independent of the initial
spectrum, entry index and lifespan. Only the threshold time can depend on
these parameters. The clock need only cover the interval through one. -/
theorem growth_rates (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hA : 0 < A) (i : ℕ)
    (ha : ∀ᶠ t in 𝓝[<] T, Rapid (f t))
    (hf : ∀ᶠ t in 𝓝[<] T, ∀ j ≥ i, ν * (scale j)^β * (T-t) ≤ 1 →
      A * (scale j)^β ≤ U β (scale j) (f t)) :
    ∀ᶠ t in 𝓝[<] T,
      A / (2*sumFactor β) * Real.log (1/(T-t)) ≤ Cascade.critical β (f t) ∧
      A / (4*sumFactor β) * Real.log (Real.log (1/(T-t))) ≤ Floor.weightedCritical β (f t) := by
  let K := 2 * (|Real.log ν| + (i:ℝ))
  have htime : ∀ᶠ t in 𝓝[<] T, t < T := eventually_mem_nhdsWithin
  have hC := sumFactor_pos hb
  filter_upwards [ha,hf,htime,near_time T K,near_time T (Real.exp K)] with t hdata h ht hl hll
  obtain ⟨n,hr,hn'⟩ := depth hu hn ht i
  have hfloor (j : ℕ) (hj : j ∈ Finset.Ico i (i+n)) := h j (Finset.mem_Ico.mp hj).1 (hr j hj)
  constructor
  · have hc := count hb hu hdata (Finset.Ico i (i+n)) hfloor
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hc
    rw [Nat.cast_add] at hn'
    have hdepth : Real.log (1/(T-t)) ≤ 2 * (n:ℝ) := by
      unfold K at hl
      linarith only [hl,hn']
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_left hdepth hA.le]
  · have hc := log_count hb hu hA (Rayleigh.mass_sum hdata).summable
      (Sum.weightedSeries hb hu hdata) i n hfloor
    have hp := (Real.exp_pos K).trans hll
    have hdepth := harmonic_depth i n (abs_nonneg _) hp hn'
      ((Real.lt_log_iff_exp_lt hp).mpr hll).le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_left hdepth hA.le]

end DSQG.Power
