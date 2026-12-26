/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideIntervals

/-!
# Backward inference on finite nested time intervals

The estimates are applied exclusively to a given forward solution.
The induction uses all lower dyadic cutoffs to control the gradient.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide
open Set Filter
open Endpoint (scale scale_ge scale_succ)
open scoped Topology

variable {β ν K S T : ℝ} {a b : Field} {f : History} {σ : Set.Ioc 0 β}

def Frame {β : ℝ} (σ : Set.Ioc 0 β) (ν K S : ℝ) (f : History) (j : ℕ) : Prop :=
  ∀ i ≤ j, ∀ r ∈ Icc (S - width σ ν K (scale i)) S,
    U5 (scale i) (f r) ≤ bound σ ν K (scale i)

theorem step_width (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K) {i j : ℕ} (h : i ≤ j) :
    width σ ν K (scale j) ≤ width σ ν K (scale i) :=
  width_mono σ hn hK (zero_lt_one.trans_le (scale_ge i))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

private theorem advance (hf : Solves β ν a f S) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hstart : width σ ν K 1 ≤ S)
    (j : ℕ) (hj : Frame σ ν K S f j)
    (hend : factor n σ * U5 (scale (j+1)) (f S) < bound σ ν K (scale (j+1))) :
    ∀ r ∈ Icc (S - width σ ν K (scale (j+1))) S,
      U5 (scale (j+1)) (f r) ≤ bound σ ν K (scale (j+1)) := by
  have hM := scale_ge j
  have hp := zero_lt_one.trans_le hM
  have hN := scale_ge (j+1)
  have hKtime := (width_mono σ hn hK zero_lt_one hM).trans hstart
  have hNtime := (width_mono σ hn hK zero_lt_one hN).trans hstart
  have hleft := sub_nonneg.mpr hNtime
  have hc : ContinuousOn (fun r => U5 (scale (j+1)) (f r))
      (Icc (S-width σ ν K (scale (j+1))) S) :=
    (continuousOn_const.mul (Z5_cont hf hb hu hN)).mono (Icc_subset_Icc_left hleft)
  have he := (le_mul_of_one_le_left (U5_nonneg hN _) (factor_one n σ)).trans_lt hend
  by_contra! h
  have ht := sub_le_self S (width_pos σ hn hK (zero_lt_one.trans_le hN)).le
  obtain ⟨s,hs,heq,hrest⟩ := Floor.last_crossing ht hc he h
  have hs0 := hleft.trans hs.1
  have hsdata := (hf.datum_at (show s ∈ Icc 0 S from ⟨hs0,hs.2.le⟩)).2
  have hlo (t : ℝ) (ht' : t ∈ Icc (S - width σ ν K (scale j)) S) :
      Held σ ν K (scale j) (f t) := by
    have hd := (hf.datum_at (show t ∈ Icc 0 S from
      ⟨(sub_nonneg.mpr hKtime).trans ht'.1,ht'.2⟩)).2
    refine ⟨hj j le_rfl t ht',ladder hd σ hu hn hK j ?_⟩
    intro i hi
    exact hj i hi t ⟨(sub_le_sub_left (step_width σ hn hK hi) S).trans ht'.1,ht'.2⟩
  have hwin : S - width σ ν K (scale j) + 1 / freq σ ν K (scale j) ≤ s := by
    have hnest := width_step σ hu hn hK hp
    rw [← scale_succ] at hnest
    have h1 := div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 1024)
      (freq_pos σ hn hK hp).le
    linarith only [hs.1,hnest,h1]
  have hy := smooth_at hf n hnβ hb hu hn hK hM hKtime hlo hwin hs.2.le
  have hratio : Y5 (scale (j+1)) (f s) ≤
      128 * cutoff n β ν (freq σ ν K (scale (j+1))) * Z5 (scale (j+1)) (f s) := by
    rw [scale_succ] at heq ⊢
    exact ratio_at_contact hsdata n hb hu hn hK hM heq hy
  have hret := retain_at hf n hb hu hn hK hN hs hs0 (by
    intro t ht'
    have hd := (hf.datum_at (show t ∈ Icc 0 S from ⟨hs0.trans ht'.1,ht'.2⟩)).2
    refine ⟨hrest t ht',ladder hd σ hu hn hK (j+1) ?_⟩
    intro i hi
    rcases hi.eq_or_lt with rfl | hi'
    · exact hrest t ht'
    exact hj i (Nat.le_of_lt_succ hi') t ⟨(sub_le_sub_left (step_width σ hn hK hi) S).trans
      (hs.1.trans ht'.1),ht'.2⟩) hratio
  exact hend.not_ge (heq.ge.trans hret)

theorem frame (hf : Solves β ν a f S) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hstart : width σ ν K 1 ≤ S) (hmass : mass a ≤ bound σ ν K 1)
    (j : ℕ) (hend : ∀ i ≤ j, factor n σ * U5 (scale i) (f S) < bound σ ν K (scale i)) :
    Frame σ ν K S f j := by
  induction j with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,show scale 0 = 1 by simp [scale]]
    intro r hr
    have hr' : r ∈ Icc 0 S := ⟨(sub_nonneg.mpr hstart).trans hr.1,hr.2⟩
    exact (U5_one (hf.rapid.atTime hr')).trans ((hf.mass_le hb hu hn hr').trans hmass)
  | succ j ih =>
    have hj := ih (fun i hi => hend i (hi.trans (Nat.le_succ _)))
    intro i hi
    rcases hi.eq_or_lt with rfl | hi'
    · exact advance hf n hnβ hb hu hn hK hstart j hj (hend _ le_rfl)
    exact hj i (Nat.le_of_lt_succ hi')

theorem frame_at_trace (hf : FiniteMaximal β ν a f T) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hstart : width σ ν K 1 ≤ T/2) (hmass : mass a ≤ bound σ ν K 1)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (J : ℕ) (hend : ∀ j ≤ J, factor n σ * U5 (scale j) b < bound σ ν K (scale j)) :
    ∀ j ≤ J, ∀ t ∈ Ico (T - width σ ν K (scale j)) T,
      U5 (scale j) (f t) ≤ bound σ ν K (scale j) := by
  have he (j : ℕ) (hj : j ≤ J) : ∀ᶠ r in 𝓝[<] T, factor n σ * U5 (scale j) (f r) <
      bound σ ν K (scale j) :=
    ((U5_limit hf hb hu hn htrace (scale_ge j)).const_mul (factor n σ)).eventually
      (gt_mem_nhds (hend j hj))
  have hh : ∀ᶠ r in 𝓝[<] T, ∀ i ≤ J,
      factor n σ * U5 (scale i) (f r) < bound σ ν K (scale i) := by
    have hv := (eventually_all_finset (Finset.range (J+1))).mpr
      (fun i hi => he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    filter_upwards [hv] with r hr
    intro i hi
    exact hr i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  intro j hj t ht
  have hlate : max (T/2) t < T := max_lt (half_lt_self hf.1) ht.2
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[<] T, r ∈ Ioo (max (T/2) t) T from
    Ioo_mem_nhdsLT hlate).and hh).exists
  have hr0 := (le_max_left _ _).trans_lt hr.1
  have hrt := (le_max_right _ _).trans_lt hr.1
  have hsol := hf.2.1 r ((half_pos hf.1).trans hr0) hr.2
  exact frame hsol n hnβ hb hu hn hK (hstart.trans hr0.le) hmass J hr' j hj t
    ⟨(sub_le_sub_right hr.2.le _).trans ht.1,hrt.le⟩

end DSQG.Cascade.Wide
