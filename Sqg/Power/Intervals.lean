/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Retain

/-! # Passing a last contact estimate from a smaller to a larger cutoff -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set

def Below (β ν N M t : ℝ) (f : History) : Prop :=
  ∀ s ∈ Icc (t - 2*width β / rate β ν N M) t, U β M (f s) ≤ allowance β ν N

variable {N M K ν β s t : ℝ} {a : Field} {f : History}

theorem smooth_at (hf : Solves β ν a f t)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N)
    (ht : 2*width β / rate β ν N M ≤ t) (hh : Below β ν N M t f)
    (hs : t - 2*width β / rate β ν N M + 1 / rate β ν N M ≤ s) (hst : s ≤ t) :
    Y β M (f s) ≤ 2 * comparison β N M * allowance β ν N / M := by
  let d := 1 / rate β ν N M
  have hd : 0 < d := one_div_pos.mpr
    (rate_pos β hn (zero_lt_one.trans_le (hM.trans hm)) (zero_lt_one.trans_le hM))
  have hs' : 0 < s := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) hd) hs
  have he : s - d + d = s := sub_add_cancel _ _
  have hsol := hf.shorten (T := s-d+d) (he.symm ▸ hs' : 0 < s-d+d) (he.trans_le hst)
  have hx := hsol.restart (by unfold d; linarith only [ht,hs] : 0 ≤ s-d) hd
  have h := smooth hx hb hu hn hM hm (fun r hr => hh (r + (s-d)) (by
    change r ∈ Icc 0 d at hr
    change t - 2*width β / rate β ν N M + d ≤ s at hs
    exact ⟨by linarith only [hr.1,hs],by linarith only [hr.2,hst]⟩))
  change Y β M (f (d + (s-d))) ≤ _ at h
  rwa [add_sub_cancel] at h

theorem retain_at (hf : Solves β ν a f t)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M) (hm : M ≤ N)
    (hs : s ∈ Ico (t-2*width β/rate β ν N M) t) (hs0 : 0 ≤ s)
    (h : ∀ r ∈ Icc s t, U β M (f r) ≤ allowance β ν N)
    (hi : Y β M (f s) ≤ 64 * comparison β N M * Z β M (f s)) :
    U β M (f s) ≤ factor β * U β M (f t) := by
  have hpos := rate_pos β hn (zero_lt_one.trans_le (hM.trans hm)) (zero_lt_one.trans_le hM)
  have hh : rate β ν N M * (t-s) ≤ 2*width β :=
    (le_div_iff₀' hpos).mp (by linarith only [hs.1])
  have hsol : Solves β ν a f (s + (t-s)) := by rwa [add_sub_cancel]
  have hv := last_value (hsol.restart hs0 (sub_pos.mpr hs.2)) hb hu hn hM hm hh
    (fun r hr => h (r+s) ⟨le_add_of_nonneg_left hr.1,le_sub_iff_add_le.mp hr.2⟩) hi
  simpa only [sub_add_cancel] using hv

theorem ratio_at_contact {b : Field} (hdata : Rapid b)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hN : 0 < N) (hK : 1 ≤ K)
    (hi : U β (2*K) b = allowance β ν N)
    (hy : Y β K b ≤ 2 * comparison β N K * allowance β ν N / K) :
    Y β (2*K) b ≤ 64 * comparison β N (2*K) * Z β (2*K) b := by
  have hp := zero_lt_one.trans_le hK
  have hle := comparison_mono hb hN hp
    (show K ≤ 2*K by linarith only [hp])
  have h := (le_div_iff₀ hp).mp hy
  have hh := mul_le_mul_of_nonneg_right hle (Window.allowance_positive hb hn hN).le
  have hv : Y β K b * K ≤ 2 * comparison β N (2*K) * allowance β ν N := by
    linarith only [h,hh]
  rw [← hi,U] at hv
  apply le_of_mul_le_mul_right _ hp
  linarith only [hv,mul_le_mul_of_nonneg_right (Y_ratio hdata hb hu hK) hp.le]

end DSQG.Power
