/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.StageAux
public import Sqg.Adaptive.Basic
public import Sqg.Adaptive.Sums
public import Sqg.Adaptive.Rate
public import Sqg.Adaptive.Deriv
public import Sqg.Adaptive.Gronwall
import Mathlib.Tactic.Linarith

/-! # Propagating the observation budget to the next cutoff -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span span_pos)

variable (p : Frame) {B : Barrier} {m : ℕ} {u v : ℝ}

/-- While the monitored moments stay below their individual bounds,
the initial allowance controls the entire interval. Passing to the next
cutoff releases the fee and pays for both the difference and the drift. -/
theorem stage (hr : regular p B) (hm : m < p.J) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ span p.β + m) (hl : v-u ≤ span p.β) (hp : pot p B m u ≤ cap p.β / 2)
    (hh : ∀ z ∈ Icc u v, held p B m z) :
    0 < allowance p B m u ∧ allowance p B m u ≤ 1 ∧
    (∀ z ∈ Icc u v, p.rate m z ≤ allowance p B m u) ∧
    bill p B m v ≤ cap p.β ∧
    pot p B (m+1) v + part p B m v + 32 * span p.β * allowance p B m u ≤ pot p B m u := by
  let P := allowance p B m u
  have ht := p.top_bound hm.le hv
  have hsub := Icc_subset_Icc hu ht
  have hu' : u ∈ Icc 0 p.top := ⟨hu,huv.le.trans ht⟩
  rw [pot,due_step p hm.le B] at hp
  obtain ⟨hP,hP1,hbill,hpay⟩ :=
    Stage.limits (P := P) p.hb (cost_pos p hr hm.le) (fee_nn p hr hu' m)
      (fee_le_bill p hr hu' m) (due_nn p hr (m+1)) hp rfl
  have hvel : ∀ z ∈ Icc u v, feePart p B m z ≤ feePart p B m u + 32 * span p.β * P →
      p.rate m z ≤ P := by
    intro z hz hfee
    exact (rate_le p hr hm.le (hsub hz) (hz.2.trans hv) (hh z hz)).trans
      (Stage.rate_budget p.hb hP rfl hfee)
  have htime : 16 * P * (v-u) ≤ 16 * span p.β * P := by
    linarith only [mul_le_mul_of_nonneg_left hl hP.le]
  have hstrict : 16 * P * (v-u) < 32 * span p.β * P := by
    linarith only [htime,mul_pos (span_pos p.hb) hP]
  have hbar := two_levels huv (show 0 < 16 * P by positivity) hstrict
    ((bill_cont p B m).mono hsub) ((fee_cont p B m).mono hsub)
    ((remain_cont p B m).mono hsub) (by
      intro z hz hx hy
      have hc := Ioo_subset_Icc_self hz
      have hz' : z ∈ Ioo 0 p.top := ⟨hu.trans_lt hz.1,hz.2.trans_le ht⟩
      have hs := quotients p hr hm.le (hsub hc) (hc.2.trans hv) (hh z hc) (hx.trans hbill)
      have hbound := mul_le_mul_of_nonneg_left (hvel z hc hy) (by norm_num : (0:ℝ) ≤ 16)
      obtain ⟨⟨dx,hdx,hx'⟩,⟨dy,hdy,hy'⟩,⟨dr,hdr,hR⟩⟩ := derivatives p hr hm.le hz' hs
      exact ⟨⟨dx,hdx,hx'.trans hbound⟩,⟨dy,hdy,hy'.trans hbound⟩,⟨dr,hdr,hR.trans hbound⟩⟩)
  refine ⟨hP,hP1,fun z hz => hvel z hz (hbar.1 z hz).2,
    (hbar.1 v (right_mem_Icc.mpr huv.le)).1.trans hbill,?_⟩
  change pot p B (m+1) v + part p B m v + 32 * span p.β * P ≤ pot p B m u
  unfold pot
  linarith only [hbar.2,htime,hpay,remain_step p hm B v,due_step p hm.le B,bill_split p m u B]

end DSQG.Adaptive
