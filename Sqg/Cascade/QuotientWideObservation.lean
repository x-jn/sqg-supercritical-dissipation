/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideWeight

/-!
# An observation strictly before the endpoint

A simultaneous small observation at all lower scales would give the same
bounds up to the terminal time. The argument uses only forward estimates.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Set
open Endpoint (scale scale_ge)

variable {β ν K M N S T s : ℝ} {a : Field} {f : History} {σ : Ioc 0 β}

private theorem short_step (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hK : 0 < K) (i : ℕ) (ht : 4 * freq σ ν K (scale i) * S ≤ 1)
    (hi : U5 (scale i) a < bound σ ν K (scale i) / 2)
    (hlower : ∀ t ∈ Ioo 0 S, ∀ k < i, U5 (scale k) (f t) ≤ bound σ ν K (scale k)) :
    U5 (scale i) (f S) ≤ bound σ ν K (scale i) := by
  let M := scale i
  let B := bound σ ν K M
  let A := freq σ ν K M
  have hm : 1 ≤ M := scale_ge i
  have hp := zero_lt_one.trans_le hm
  have hB : 0 < B := bound_pos σ hn hK hp
  have hA : 0 < A := freq_pos σ hn hK hp
  have hc : ContinuousOn (fun t => U5 M (f t)) (Icc 0 S) :=
    continuousOn_const.mul (Z5_cont hf hb hu hm)
  apply short_growth hf.pos hc (show 0 < 2 * A * B by positivity)
  · rw [hf.initial]
    change U5 M a < B - 2*A*B*S
    change U5 M a < B / 2 at hi
    change 4 * A * S ≤ 1 at ht
    linarith only [hi,mul_le_mul_of_nonneg_right ht hB.le]
  intro t ht' h
  have ha := hf.datum_at (Ioo_subset_Icc_self ht')
  have hg : 1024 * grad M (f t) ≤ A := by
    apply ladder ha.2 σ hu hn hK i
    intro k hk
    rcases hk.eq_or_lt with rfl | hlt
    · exact h
    exact hlower t ht' k hlt
  have hF : F (v5 M) (f t) ≤ 512 * grad M (f t) * Z5 M (f t) :=
    (abs_le.mp (wide_flux_bound hm (Or.inr rfl) ha)).2
  have hh := mul_le_mul_of_nonneg_right hg (U5_nonneg hm (f t))
  have hd := mul_nonneg (mul_pos hp hn).le (G5_nonneg (β:=β) hm (f t))
  have h' : A*U5 M (f t) ≤ A*B := mul_le_mul_of_nonneg_left h hA.le
  unfold U5 at hh h'
  refine ⟨_,(Z5_deriv hf hb hu hm ht').const_mul M,?_⟩
  linarith only [hh,hd,h',mul_pos hA hB,mul_le_mul_of_nonneg_left hF hp.le]

private theorem freq_mono (σ : Ioc 0 β) (hb : 0 < β) (hn : 0 < ν) (hK : 0 < K)
    (hM : 0 < M) (h : M ≤ N) : freq σ ν K M ≤ freq σ ν K N :=
  mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le h (half_pos σ.property.1).le) hK.le)
    (Real.rpow_le_rpow hM.le h hb.le)) hn.le

theorem after_observation (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hs : s ∈ Ioo 0 T) (J : ℕ) (hJ : K ≤ (scale J)^(β-σ.val/2))
    (htime : ν * (scale J)^β * (T-s) ≤ 1/8)
    (hinit : ∀ i ≤ J, U5 (scale i) (f s) < bound σ ν K (scale i) / 2) :
    ∀ i ≤ J, ∀ t ∈ Ioo s T, U5 (scale i) (f t) ≤ bound σ ν K (scale i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi t ht
    have hsol : Solves β ν a f (s + (t-s)) := by
      rw [add_sub_cancel]
      exact hf.2.1 t (hs.1.trans ht.1) ht.2
    have hsub := hsol.restart hs.1.le (sub_pos.mpr ht.1)
    have hfreq := (freq_mono σ hb hn hK (zero_lt_one.trans_le (scale_ge i))
      (show scale i ≤ scale J from pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)).trans
      (freq_upper σ hn (zero_lt_one.trans_le (scale_ge J)) hJ)
    have hshort : 4 * freq σ ν K (scale i) * (t-s) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hfreq (sub_nonneg.mpr ht.1.le)
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le s)
        (mul_pos hn (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge J)) β)).le
      linarith only [h1,h2,htime]
    have h := short_step hsub hb hu hn hK i hshort (hinit _ hi) (by
      intro r hr k hk
      exact ih k hk (hk.le.trans hi) (r+s)
        ⟨lt_add_of_pos_left s hr.1,(lt_sub_iff_add_lt.mp hr.2).trans ht.2⟩)
    simpa only [sub_add_cancel] using h

theorem observation_peak (hf : FiniteMaximal β ν a f T) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K)
    (hstart : width σ ν K 1 ≤ T/2) (hmass : mass a ≤ bound σ ν K 1)
    (hs : s ∈ Ico (T/2) T) (J : ℕ) (hJ : K ≤ (scale J)^(β-σ.val/2))
    (htime : ν * (scale J)^β * (T-s) ≤ 1/8) :
    ∃ j ≤ J, bound σ ν K (scale j) ≤ 2 * factor n σ * U5 (scale j) (f s) := by
  by_contra! h
  have hs0 := (half_pos hf.1).trans_le hs.1
  have hsol := hf.2.1 s hs0 hs.2
  have hsmall (j : ℕ) (hj : j ≤ J) :
      factor n σ * U5 (scale j) (f s) < bound σ ν K (scale j) / 2 := by
    linarith only [h j hj]
  have hpre := frame hsol n hnβ hb hu hn hK (hstart.trans hs.1) hmass J
    (fun j hj => (hsmall j hj).trans (half_lt_self (bound_pos σ hn hK
      (zero_lt_one.trans_le (scale_ge j)))))
  have hpost := after_observation hf hb hu hn hK ⟨hs0,hs.2⟩ J hJ htime
    (fun j hj => (le_mul_of_one_le_left (U5_nonneg (scale_ge j) _) (factor_one n σ)).trans_lt
      (hsmall j hj))
  have hframe : ∀ j ≤ J, ∀ t ∈ Ico (T - width σ ν K (scale j)) T,
      U5 (scale j) (f t) ≤ bound σ ν K (scale j) := by
    intro j hj t ht
    rcases le_or_gt t s with hts | hst
    · exact hpre j hj t ⟨(sub_le_sub_right hs.2.le _).trans ht.1,hts⟩
    exact hpost j hj t ⟨hst,ht.2⟩
  obtain ⟨r,hr,hw⟩ := common_window hf hb hu hn hK hstart J hJ hframe
  exact no_common_window hf hb hu hn hK hr hw

end DSQG.Cascade.Wide
