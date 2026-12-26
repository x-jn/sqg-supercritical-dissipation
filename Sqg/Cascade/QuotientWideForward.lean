/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideNest

/-!
# Propagating the terminal bounds onto a common open interval

An adjacent cutoff has a bounded ratio even before waiting. This controls
the extra annulus in the gradient estimate. Dissipation then returns the
larger cutoff to its own bound.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide
open Set
open Endpoint (scale scale_ge scale_succ)

variable {β ν K S T u : ℝ} {a : Field} {f : History} {σ : Set.Ioc 0 β}

private theorem next_gradient (ha : Rapid a) (hu : β ≤ 1)
    (hn : 0 < ν) (hK : 0 < K) (j : ℕ) (hj : K ≤ (scale j)^(β-σ.val/2))
    (h : ∀ i ≤ j, U5 (scale i) a ≤ bound σ ν K (scale i)) :
    1024 * grad (2*scale j) a ≤ ν * (scale j)^β / 4 := by
  have hm := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hB := bound_pos σ hn hK hp
  have h1 : ∀ i ≤ j+1, U5 (scale i) a ≤ 128 * bound σ ν K (scale i) := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi'
    · rw [scale_succ]
      linarith only [U5_jump ha hm,h j le_rfl,(bound_step σ hu hn hK hp).1,hB]
    exact (h i (Nat.le_of_lt_succ hi')).trans
      (le_mul_of_one_le_left (bound_pos σ hn hK (zero_lt_one.trans_le (scale_ge i))).le
        (by norm_num))
  have hg := grad_wide ha σ hu hn hK (j+1) h1
  rw [scale_succ] at hg
  linarith only [hg,(freq_step σ hu hn hK hp).2,freq_upper σ hn hp hj]

private theorem fall (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hK : 0 < K) (j : ℕ) (hj : K ≤ (scale j)^(β-σ.val/2))
    (h : ∀ i ≤ j, U5 (scale i) a ≤ bound σ ν K (scale i))
    (hh : bound σ ν K (2*scale j) ≤ U5 (2*scale j) a) :
    (2*scale j) * (2 * (F (v5 (2*scale j)) a - ν * G5 β (2*scale j) a)) <
      -(ν * (scale j)^β * bound σ ν K (scale j)) := by
  let M := scale j
  have hm : 1 ≤ M := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hB := bound_pos σ hn hK hp
  have hA : 0 < ν * M^β := by positivity
  have hg := next_gradient ha.2 hu hn hK j hj h
  have hF : F (v5 (2*M)) a ≤ 512 * grad (2*M) a * Z5 (2*M) a :=
    (abs_le.mp (wide_flux_bound (twice_ge hm) (Or.inr rfl) ha)).2
  have hF' : (2*M)*(2*F (v5 (2*M)) a) ≤ (ν*M^β/4) * U5 (2*M) a := by
    have h' := mul_le_mul_of_nonneg_right hg (U5_nonneg (twice_ge hm) a)
    unfold U5 at h' ⊢
    linarith only [h',mul_le_mul_of_nonneg_left hF hp.le]
  have hhigh := (bound_step σ hu hn hK hp).1.trans hh
  linarith only [hF',mul_le_mul_of_nonneg_left (G5_lower ha.2 hm hb hu) hn.le,
    mul_le_mul_of_nonneg_left (h j le_rfl) hA.le,
    mul_le_mul_of_nonneg_left hhigh hA.le,mul_pos hA hB]

theorem next_after_wait (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hK : 0 < K) (j : ℕ) (hj : K ≤ (scale j)^(β-σ.val/2))
    (hu0 : 0 ≤ u) (ht : 64 / (ν * (scale j)^β) ≤ S-u)
    (h : ∀ t ∈ Icc u S, ∀ i ≤ j, U5 (scale i) (f t) ≤ bound σ ν K (scale i)) :
    U5 (scale (j+1)) (f S) ≤ bound σ ν K (scale (j+1)) := by
  rw [scale_succ]
  have hm := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hA : 0 < ν * (scale j)^β := by positivity
  have hB := bound_pos σ hn hK hp
  have hsu : u < S := sub_pos.mp ((by positivity : 0 < 64 / (ν * (scale j)^β)).trans_le ht)
  have hc : ContinuousOn (fun t => U5 (2*scale j) (f t)) (Icc u S) :=
    (continuousOn_const.mul (Z5_cont hf hb hu (twice_ge hm))).mono (Icc_subset_Icc_left hu0)
  apply after_wait hsu hc (mul_pos hA hB)
  · have ha := hf.rapid.atTime (show u ∈ Icc 0 S from ⟨hu0,hsu.le⟩)
    have htime := (div_le_iff₀ hA).mp ht
    have hi := h u (left_mem_Icc.mpr hsu.le) j le_rfl
    linarith only [U5_jump ha hm,hi,mul_le_mul_of_nonneg_right htime hB.le,
      bound_pos σ hn hK (show 0 < 2*scale j by positivity)]
  intro t ht' hlarge
  have ht0 : t ∈ Ioo 0 S := ⟨hu0.trans_lt ht'.1,ht'.2⟩
  exact ⟨_,(Z5_deriv hf hb hu (twice_ge hm) ht0).const_mul (2*scale j),
    fall (hf.datum_at (Ioo_subset_Icc_self ht0)) hb hu hn hK j hj
      (h t (Ioo_subset_Icc_self ht')) hlarge⟩

theorem common_window (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hstart : width σ ν K 1 ≤ T/2)
    (j₀ : ℕ) (hj₀ : K ≤ (scale j₀)^(β-σ.val/2))
    (he : ∀ j ≤ j₀, ∀ t ∈ Ico (T - width σ ν K (scale j)) T,
      U5 (scale j) (f t) ≤ bound σ ν K (scale j)) :
    ∃ s ∈ Ioo 0 T, ∀ t ∈ Ioo s T, ∀ i : ℕ, U5 (scale i) (f t) ≤ bound σ ν K (scale i) := by
  let s := T - width σ ν K (scale j₀)/2
  let start := fun j => s - width σ ν K (scale j)/2
  have hp (j : ℕ) := zero_lt_one.trans_le (scale_ge j)
  have hwidth (j : ℕ) := width_pos σ hn hK (hp j)
  have hsmall (j : ℕ) := (width_mono σ hn hK zero_lt_one (scale_ge j)).trans hstart
  have hpos (j : ℕ) : 0 < start j := by
    unfold start s
    linarith only [hsmall j,hsmall j₀,hf.1]
  have hframe (j : ℕ) (hj : j₀ ≤ j) : ∀ t ∈ Ico (start j) T, ∀ i ≤ j,
      U5 (scale i) (f t) ≤ bound σ ν K (scale i) := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro t ht i hi
      apply he i hi t
      have hi' := step_width σ hn hK hi
      have ht' := ht.1
      unfold start s at ht'
      exact ⟨by linarith only [hi',ht'],ht.2⟩
    | succ j hj ih =>
      intro t ht i hi
      have hK' := hj₀.trans (Real.rpow_le_rpow (hp j₀).le
        (show scale j₀ ≤ scale j from pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
        (offset_pos σ).le)
      have hA := freq_pos σ hn hK (hp j)
      have hm := hp j
      have hδ := width_step σ hu hn hK (hp j)
      rw [← scale_succ] at hδ
      have hrate : 128 / (ν * (scale j)^β) ≤ 1024 / freq σ ν K (scale j) := by
        rw [div_le_div_iff₀ (by positivity) hA]
        linarith only [freq_upper σ hn (hp j) hK',hA]
      have htime : 64 / (ν * (scale j)^β) ≤ t-start j := by
        have hleft := ht.1
        unfold start at hleft ⊢
        simp only [div_eq_mul_inv] at hrate hleft hδ ⊢
        linarith only [hδ,hrate,hleft]
      have ht0 : start j < t := sub_pos.mp
        ((by positivity : 0 < 64 / (ν * (scale j)^β)).trans_le htime)
      rcases hi.eq_or_lt with rfl | hi'
      · exact next_after_wait (hf.2.1 t ((hpos j).trans ht0) ht.2) hb hu hn hK j hK'
          (hpos j).le htime (fun r hr => ih r ⟨hr.1,hr.2.trans_lt ht.2⟩)
      exact ih t ⟨ht0.le,ht.2⟩ i (Nat.le_of_lt_succ hi')
  have hs : s ∈ Ioo 0 T := by
    unfold s
    exact ⟨by linarith only [hsmall j₀,hf.1],sub_lt_self _ (half_pos (hwidth j₀))⟩
  refine ⟨s,hs,?_⟩
  intro t ht i
  have hst : start (max j₀ i) ≤ t :=
    ((sub_le_self s (half_pos (hwidth (max j₀ i))).le).trans ht.1.le)
  exact hframe _ (le_max_left j₀ i) t ⟨hst,ht.2⟩ i (le_max_right _ _)

end DSQG.Cascade.Wide
