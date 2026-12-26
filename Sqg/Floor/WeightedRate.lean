/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Logarithm

/-!
# A double logarithm at the harmonic endpoint

The squared logarithmically weakened Sobolev seminorm accumulates a
harmonic sum over the forced scales. The coefficient in the eventual
lower bound is independent of the initial data and terminal time.
-/

@[expose] public section
noncomputable section
namespace DSQG.Floor.Weighted
open Set Filter Topology Cascade

variable {β ν T t : ℝ} {a : Field} {f : History}

private lemma active_interval (hu : β ≤ 1) (hn : 0 < ν) (ht : t < T) (i : ℕ) :
    ∃ n : ℕ, (∀ j ∈ Finset.Ico i (i+n), ν * (Endpoint.scale j)^β * (T-t) ≤ 256) ∧
      Real.log (1/(T-t)) ≤ (|Real.log ν| + 1) * (((i+n : ℕ):ℝ) + 1) := by
  have hex : ∃ n : ℕ, (T-t)⁻¹ < ν * Endpoint.scale (i+n) := by
    obtain ⟨n, h⟩ := pow_unbounded_of_one_lt ((T-t)⁻¹ / ν) (by norm_num : (1:ℝ) < 2)
    exact ⟨n, (div_lt_iff₀' hn).mp (h.trans_le
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left n i)))⟩
  let n := Nat.find hex
  refine ⟨n, ?_, ?_⟩
  · intro j hj
    have hmem := Finset.mem_Ico.mp hj
    have h := Nat.find_min hex (show j-i < n by omega)
    rw [Nat.add_sub_of_le hmem.1] at h
    have h' : ν * Endpoint.scale j * (T-t) ≤ 1 := by
      rw [← le_div_iff₀ (sub_pos.mpr ht), one_div]
      exact le_of_not_gt h
    have he : (Endpoint.scale j)^β ≤ Endpoint.scale j :=
      (Real.rpow_le_rpow_of_exponent_le (Endpoint.scale_ge j) hu).trans_eq (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hn.le)
      (sub_nonneg.mpr ht.le)).trans (by linarith only [h'])
  · have h : (T-t)⁻¹ < ν * Endpoint.scale (i+n) := Nat.find_spec hex
    have hl := Real.log_le_log (inv_pos.mpr (sub_pos.mpr ht)) h.le
    rw [Real.log_mul hn.ne' (zero_lt_one.trans_le (Endpoint.scale_ge _)).ne',
      Endpoint.scale, Real.log_pow] at hl
    rw [one_div]
    have h₂ : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
    have hj := Nat.cast_nonneg (α:=ℝ) (i+n)
    linarith only [hl, le_abs_self (Real.log ν), mul_le_mul_of_nonneg_left h₂ hj,
      mul_nonneg (abs_nonneg (Real.log ν)) hj]

/-- Explicit lower bound for the squared norm with one logarithm removed. -/
theorem loglog_rate (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∀ᶠ t in 𝓝[<] T, amplitude ν / 37 * Real.log (Real.log (1/(T-t))) ≤
      weightedCritical β (f t) := by
  obtain ⟨i, hi⟩ := eventually_ready hb hn hf.1 a
  let K := amplitude ν * (Real.log (|Real.log ν| + 1) + Real.log ((i:ℝ)+1))
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  have hshort : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T-1) T := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [htime,hshort,(weighted_tendsto hf hb hu hn).eventually
    (eventually_ge_atTop K)] with t ht hs hk
  have ht' := (half_pos hf.1).trans ht.1
  have ha := ((hf.2.1 t ht' ht.2).datum_at (right_mem_Icc.mpr ht'.le)).2
  obtain ⟨n, hn', hlog⟩ := active_interval hu hn ht.2 i
  have hpos : 0 < Real.log (1/(T-t)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr ht.2)).mpr (by linarith only [hs.1]))
  have hll := Real.log_le_log hpos hlog
  rw [Real.log_mul (by positivity) (by positivity)] at hll
  have hl := (log_lower hn i n (fun j hj => pointwise hf hb hu hn j
    (hi j (Finset.mem_Ico.mp hj).1) ⟨ht.1.le, ht.2⟩ (hn' j hj))).trans
      (upper hb hu (Rayleigh.mass_sum ha).summable (series (by linarith only [hb]) hu ha) _)
  unfold K at hk
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hll (amplitude_pos hn).le, hl, hk]

end DSQG.Floor.Weighted
