/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideSmooth
public import Sqg.Cascade.QuotientWideGradient

/-!
# Passing from one scale to the next before the terminal time
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide
open Set
open Endpoint (scale scale_ge scale_succ)

variable {β ν K M s t : ℝ} {a : Field} {f : History} {σ : Set.Ioc 0 β}

def Held {β : ℝ} (σ : Set.Ioc 0 β) (ν K M : ℝ) (a : Field) : Prop :=
  U5 M a ≤ bound σ ν K M ∧ 1024 * grad M a ≤ freq σ ν K M

theorem smooth_at (hf : Solves β ν a f t) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K) (hM : 1 ≤ M)
    (ht : width σ ν K M ≤ t)
    (hh : ∀ r ∈ Icc (t - width σ ν K M) t, Held σ ν K M (f r))
    (hs : t - width σ ν K M + 1 / freq σ ν K M ≤ s) (hst : s ≤ t) :
    Y5 M (f s) ≤ 2 * cutoff n β ν (freq σ ν K M) * bound σ ν K M / M := by
  have hp := zero_lt_one.trans_le hM
  have hA := freq_pos σ hn hK hp
  let d := 1 / freq σ ν K M
  have hd : 0 < d := one_div_pos.mpr hA
  have hs' : 0 < s := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) hd) hs
  have he : s - d + d = s := sub_add_cancel _ _
  have hsol := hf.shorten (T := s-d+d) (he.symm ▸ hs' : 0 < s-d+d) (he.trans_le hst)
  have hx := hsol.restart (by unfold d; linarith only [ht,hs] : 0 ≤ s-d) hd
  have h := smooth hx n hnβ hb hu hn hM hA (freq_base σ hn hK hp)
    (bound_pos σ hn hK hp) (fun r hr => hh (r + (s-d)) (by
      change r ∈ Icc 0 d at hr
      change t - width σ ν K M + d ≤ s at hs
      exact ⟨by linarith only [hr.1,hs],by linarith only [hr.2,hst]⟩))
  change Y5 M (f (d + (s-d))) ≤ _ at h
  rwa [add_sub_cancel] at h

theorem retain_at (hf : Solves β ν a f t) (n : ℕ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K) (hM : 1 ≤ M)
    (hs : s ∈ Ico (t-width σ ν K M) t) (hs0 : 0 ≤ s)
    (h : ∀ r ∈ Icc s t, Held σ ν K M (f r))
    (hi : Y5 M (f s) ≤ 128 * cutoff n β ν (freq σ ν K M) * Z5 M (f s)) :
    U5 M (f s) ≤ factor n σ * U5 M (f t) := by
  have hp := zero_lt_one.trans_le hM
  have hA := freq_pos σ hn hK hp
  have hleft : t - span σ.val / freq σ ν K M ≤ s := hs.1
  have hh : freq σ ν K M * (t-s) ≤ span σ.val :=
    (le_div_iff₀' hA).mp (by linarith only [hleft])
  have hsol : Solves β ν a f (s + (t-s)) := by rwa [add_sub_cancel]
  have hv := retain (σ:=σ) (hsol.restart hs0 (sub_pos.mpr hs.2)) n hb hu hn hM hA
    (freq_base σ hn hK hp) hh
    (fun r hr => (h (r+s) ⟨le_add_of_nonneg_left hr.1.le,le_sub_iff_add_le.mp hr.2.le⟩).2) hi
  simpa only [sub_add_cancel] using hv

theorem ratio_at_contact (ha : Rapid a) (n : ℕ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hK : 0 < K) (hM : 1 ≤ M)
    (hi : U5 (2*M) a = bound σ ν K (2*M))
    (hy : Y5 M a ≤ 2 * cutoff n β ν (freq σ ν K M) * bound σ ν K M / M) :
    Y5 (2*M) a ≤ 128 * cutoff n β ν (freq σ ν K (2*M)) * Z5 (2*M) a := by
  have hp := zero_lt_one.trans_le hM
  have hA := freq_pos σ hn hK hp
  have hA' := freq_pos σ hn hK (show 0 < 2*M by positivity)
  have hmono : freq σ ν K M ≤ freq σ ν K (2*M) :=
    (le_add_of_nonneg_left (mul_nonneg (gap_pos σ.property.1).le hA'.le)).trans (freq_step σ hu hn hK hp).1
  have hR := cutoff_le n hb hn hA hmono
  have hB : bound σ ν K M ≤ bound σ ν K (2*M) :=
    (le_mul_of_one_le_left (bound_pos σ hn hK hp).le (by norm_num : (1:ℝ) ≤ 2)).trans
      (bound_step σ hu hn hK hp).1
  have h := (le_div_iff₀ hp).mp hy
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 2))
    hB (bound_pos σ hn hK hp).le (by have := cutoff_pos n β hn hA'; positivity)
  have hv := h.trans hh
  rw [← hi,U5] at hv
  apply le_of_mul_le_mul_right _ hp
  linarith only [hv,mul_le_mul_of_nonneg_right (Y5_jump ha hM) hp.le]

end DSQG.Cascade.Wide
