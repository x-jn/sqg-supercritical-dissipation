/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.WeightedTails
public import Sqg.Floor.Trace
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Unsynchronized cutoff divergence at a first smooth singularity

The frequency cutoff and the observation time move independently. The
same weak trace violates every nonincreasing nonsummable dyadic weight
test, including the harmonic weight.
-/

@[expose] public section
noncomputable section
namespace DSQG.Floor.Weighted
open Set Filter Topology Cascade

variable {β ν T : ℝ} {a : Field} {f : History} {b : ℕ → ℝ}

/-- A single terminal trace has all the weighted obstructions simultaneously. -/
theorem terminal_all (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ g : Field, RealMeanZero g ∧ Summable (fun k => ‖g k‖^2) ∧ mass g ≤ mass a ∧
      (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (g k))) ∧
      Tendsto (fun t => ham (f t - g)) (𝓝[<] T) (𝓝 0) ∧
      (¬ Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖g k‖^2)) ∧
      ∀ b : ℕ → ℝ, (∀ j, 0 ≤ b j) → Antitone b → ¬ Summable b →
        ¬ Summable (fun k => b (band k) * radius k ^ (4-2*β) * ‖g k‖^2) := by
  obtain ⟨g, hr, hs, hm, ht, hd, hg, -⟩ := terminal hf hb hu hn
  obtain ⟨i, hi⟩ := eventually_atTop.1 hg
  have hβ : 1/2 < β := by linarith only [hb]
  exact ⟨g, hr, hs, hm, ht, hd, obstruction hβ hu (amplitude_pos hn) hs i hi,
    fun _ h0 hmon hdiv => obstruction_monotone hβ hu (amplitude_pos hn) h0 hmon hdiv hs i hi⟩

private lemma witness_range (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b)
    (hdiv : ¬ Summable b) (i : ℕ) (K : ℝ) :
    ∃ n : ℕ, K < ∑ j ∈ Finset.Ico i (i+n), b (5*j) := by
  by_contra! h
  apply stride_five h0 hm hdiv
  apply (summable_nat_add_iff i).mp
  refine summable_of_sum_range_le (c := K) (fun j => h0 _) (fun n => ?_)
  have ht := h n
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at ht
  simpa only [Nat.add_comm i] using ht

/-- Product-filter divergence. For each prescribed lower bound one can
choose the time threshold and frequency threshold independently. -/
theorem truncated_divergence (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b) :
    Tendsto (fun p : ℝ × ℕ => truncated β b p.2 (f p.1))
      ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨i, hi⟩ := eventually_ready hb hn hf.1 a
  let C := 6 / ((2:ℝ)^(2*β-1) - 1)
  have hC : 0 < C := div_pos (by norm_num)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith only [hb])))
  refine tendsto_atTop.2 (fun K => ?_)
  obtain ⟨n, hw⟩ := witness_range h0 hm hdiv i
    ((C * K + 2 * b 0 * mass a) / amplitude ν)
  have hw' := (div_lt_iff₀' (amplitude_pos hn)).mp hw
  let s := Finset.Ico i (i+n)
  have ht : ∀ᶠ t in 𝓝[<] T, ∀ j ∈ s,
      amplitude ν * normScale β (Endpoint.scale j) ≤ U (Endpoint.scale j) (f t) := by
    rw [eventually_all_finset]
    exact fun j hj => eventually_above hf hb hu hn j (hi j (Finset.mem_Ico.mp hj).1)
  have hJ : ∀ᶠ J : ℕ in atTop, ∀ j ∈ s, 5*j ≤ J := by
    rw [eventually_all_finset]
    exact fun j _ => eventually_ge_atTop _
  have ht0 : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hf.1
  filter_upwards [((ht0.and ht).prod_mk hJ)] with p hp
  have hsol := hf.2.1 p.1 hp.1.1.1 hp.1.1.2
  have hmem := right_mem_Icc.mpr hp.1.1.1.le
  have hmass := mul_le_mul_of_nonneg_left
    (hsol.mass_le (by linarith only [hb]) hu hn hmem)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h0 0))
  have hlow := lower_truncated (by linarith only [hb]) hu h0 hm
    (Rayleigh.mass_sum (hsol.rapid.atTime hmem)).summable s hp.2 hp.1.2
  exact le_of_lt (lt_of_mul_lt_mul_left (show C * K < C * truncated β b p.2 (f p.1) by
    unfold C s at *
    linarith only [hw', hlow, hmass]) hC.le)

/-- A bounded sequence suffices to exclude a finite maximal smooth lifetime.
There is no condition relating the two sequences of observations. -/
theorem excludes_maximal (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b)
    {t : ℕ → ℝ} {J : ℕ → ℕ} (ht : Tendsto t atTop (𝓝[<] T)) (hJ : Tendsto J atTop atTop)
    {K : ℝ} (hK : ∀ᶠ n in atTop, truncated β b (J n) (f (t n)) ≤ K) :
    ¬ FiniteMaximal β ν a f T := by
  intro hf
  have h := (truncated_divergence hf hb hu hn h0 hm hdiv).comp (ht.prodMk hJ)
  obtain ⟨n, hn', hK'⟩ := ((h.eventually (eventually_gt_atTop K)).and hK).exists
  exact hn'.not_ge hK'

end DSQG.Floor.Weighted
