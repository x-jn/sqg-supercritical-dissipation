/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Counting
public import Sqg.Floor.Trace
public import Sqg.Floor.Weighted

/-! # A logarithmically weaker continuation criterion -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set Filter Topology Cascade
open Endpoint (scale scale_ge)

variable {β ν t T : ℝ} {a b : Field} {f : History}

private theorem log_step (j : ℕ) :
    Real.log (((j+1 : ℕ):ℝ)+1) - Real.log ((j:ℝ)+1) ≤ 1 / ((j:ℝ)+1) := by
  rw [← Real.log_div (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_add_one (by positivity)]
  exact le_of_eq (by ring)

theorem log_harmonic (j₀ n : ℕ) :
    Real.log (((j₀+n : ℕ):ℝ)+1) - Real.log ((j₀:ℝ)+1) ≤
      ∑ j ∈ Finset.Ico j₀ (j₀+n), 1 / ((j:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    linarith only [ih,log_step (j₀+n)]

theorem log_lower {b : Field} (hn : 0 < ν) (j₀ n : ℕ)
    (h : ∀ j ∈ Finset.Ico j₀ (j₀+n), amplitude ν * normScale β (scale j) ≤ U (scale j) b) :
    amplitude ν * (Real.log (((j₀+n : ℕ):ℝ)+1) - Real.log ((j₀:ℝ)+1)) ≤
      ∑ j ∈ Finset.Ico j₀ (j₀+n), U (scale j) b / normScale β (scale j) / ((j:ℝ)+1) := by
  refine (mul_le_mul_of_nonneg_left (log_harmonic j₀ n) (amplitude_pos hn).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    ((le_div_iff₀ (norm_pos β (zero_lt_one.trans_le (scale_ge j)))).mpr (h j hj))
    (by positivity)

private theorem harmonic_unbounded (j₀ : ℕ) (hn : 0 < ν) (K : ℝ) :
    ∃ n : ℕ, K < amplitude ν *
      (Real.log (((j₀+n : ℕ):ℝ)+1) - Real.log ((j₀:ℝ)+1)) := by
  obtain ⟨n,hn'⟩ := exists_nat_gt (Real.exp (K / amplitude ν + Real.log ((j₀:ℝ)+1)))
  refine ⟨n,(div_lt_iff₀' (amplitude_pos hn)).mp ?_⟩
  rw [lt_sub_iff_add_lt,← Real.exp_lt_exp,Real.exp_log (by positivity),Nat.cast_add]
  exact hn'.trans (by linarith only [Nat.cast_nonneg (α := ℝ) j₀])

/-- The terminal series itself diverges. We do not assign a finite value to
a divergent series and infer a norm inequality from it. -/
theorem terminal_weight (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) :
    ¬ Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖b k‖^2) := by
  intro hs
  obtain ⟨b',-,hl2,-,ht,-⟩ := terminal hf hb hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  obtain ⟨j₀,hr⟩ := eventually_ready hb hn hf.1 a
  obtain ⟨C,_,hc⟩ := weighted_upper_general hb hu
  obtain ⟨n,hn'⟩ := harmonic_unbounded j₀ hn (C * weightedCritical β b)
  exact hn'.not_ge ((log_lower hn j₀ n (fun j hj =>
    at_trace hf hb hu hn htrace j (hr j (Finset.mem_Ico.mp hj).1))).trans (hc b hl2 hs _))

theorem weighted_tendsto (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    Tendsto (fun t => weightedCritical β (f t)) (𝓝[<] T) atTop := by
  obtain ⟨j₀,hr⟩ := eventually_ready hb hn hf.1 a
  obtain ⟨C,hC,hc⟩ := weighted_upper hb hu
  apply tendsto_atTop.2
  intro K
  obtain ⟨n,hn'⟩ := harmonic_unbounded j₀ hn (C*K)
  let s := Finset.Ico j₀ (j₀+n)
  have he : ∀ᶠ t in 𝓝[<] T, ∀ j ∈ s,
      amplitude ν * normScale β (scale j) ≤ U (scale j) (f t) :=
    (eventually_all_finset s).2 fun j hj =>
      eventually_above hf hb hu hn j (hr j (Finset.mem_Ico.mp hj).1)
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hf.1
  filter_upwards [he,ht] with t he' ht'
  have ha := ((hf.2.1 t ht'.1 ht'.2).datum_at (right_mem_Icc.mpr ht'.1.le)).2
  exact le_of_mul_le_mul_left (hn'.le.trans ((log_lower hn j₀ n he').trans (hc _ ha s))) hC

theorem critical_tendsto (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    Tendsto (fun t => critical β (f t)) (𝓝[<] T) atTop := by
  refine tendsto_atTop_mono' _ ?_ (weighted_tendsto hf hb hu hn)
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hf.1
  filter_upwards [ht] with t ht'
  have ha := ((hf.2.1 t ht'.1 ht'.2).datum_at (right_mem_Icc.mpr ht'.1.le)).2
  apply hasSum_le _ (Weighted.series (by linarith only [hb]) hu ha).hasSum
    (critical_series hb hu ha).hasSum
  intro k
  have hr := radius_nonneg k
  exact mul_le_mul_of_nonneg_right (div_le_self (Real.rpow_nonneg hr _)
    (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right hr)))) (sq_nonneg _)

theorem log_rate (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∀ᶠ t in 𝓝[<] T, amplitude ν / (64 * Real.log 2) * Real.log (1 / (T-t)) ≤
      critical β (f t) := by
  obtain ⟨C,hC⟩ := log_bound hf hb hu hn
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < 32 * Real.log 2 := by positivity
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  filter_upwards [ht,(critical_tendsto hf hb hu hn).eventually
    (eventually_ge_atTop (C/(32*Real.log 2)))] with t ht' he
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hC t ⟨ht'.1.le,ht'.2⟩,(div_le_iff₀ hp).mp he]

end DSQG.Floor
