/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Basic

/-!
# Controlling the comparison radius during a single step

The decrease in the potential pays for changing the cutoff and for the
transport from the previous observation. At the first observation the
smallness of the truncated Hamiltonian replaces a strict ratio bound.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span span_pos)

variable {β s t x A d : ℝ}

private theorem coeff_pos (hb : 0 < β) : 0 < 128 * unitCost β :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (unitCost_ge hb))

private theorem quote_pos (hb : 0 < β) (s : ℝ) : 0 < quote β s :=
  mul_pos (coeff_pos hb) (Real.exp_pos _)

private theorem quote_cap (hb : 0 < β) (hs : s ≤ cap β / 2) : quote β s ≤ ceiling β := by
  have hf := factor_pos β
  have he : 256 * factor β * cap β = 1 := by
    unfold cap
    exact mul_div_cancel₀ _ (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (coeff_pos hb).le
  linarith only [he, mul_le_mul_of_nonneg_left hs hf.le]

private theorem consume (hb : 0 < β) (ha : 0 < A) (hl : d ≤ span β)
    (hd : t + x + 32 * span β * A ≤ s) :
    quote β t * (1 + 32 * factor β * x) * Real.exp (2*A*d) ≤ quote β s := by
  have hsa := mul_pos (span_pos hb) ha
  have htime : 2*A*d ≤ 32 * factor β * (32 * span β * A) := by
    linarith only [mul_le_mul_of_nonneg_left hl ha.le,
      le_mul_of_one_le_left hsa.le (factor_ge hb), hsa]
  have hpow : 32 * factor β * t + 32 * factor β * x + 2*A*d ≤ 32 * factor β * s := by
    linarith only [htime, mul_le_mul_of_nonneg_left hd (factor_pos β).le]
  have hinc : 1 + 32 * factor β * x ≤ Real.exp (32 * factor β * x) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ quote β t * Real.exp (32 * factor β * x) * Real.exp (2*A*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc
        (quote_pos hb t).le) (Real.exp_pos _).le
    _ = 128 * unitCost β * Real.exp (32 * factor β * t + 32 * factor β * x + 2*A*d) := by
      rw [Real.exp_add, Real.exp_add, quote]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (coeff_pos hb).le

private theorem initial_cost {R : ℝ} (hb : 0 < β) (hr : 1 ≤ R) (hc : R ≤ ceiling β)
    (hd : 0 < d) (hl : d ≤ span β) :
    (1 + 2 * (R * Real.exp (2*1*d))^β)*d ≤ startCost β := by
  have hr' := zero_le_one.trans hr
  have hexp : Real.exp (2*1*d) ≤ factor β :=
    Real.exp_le_exp.mpr (by linarith only [hl])
  have h := Real.rpow_le_rpow (mul_nonneg hr' (Real.exp_pos _).le)
    (mul_le_mul hc hexp (Real.exp_pos _).le (hr'.trans hc)) hb.le
  have hpos := Real.rpow_nonneg (mul_nonneg (hr'.trans hc) (factor_pos β).le) β
  exact mul_le_mul (by linarith only [h]) hl hd.le (by linarith only [hpos])

variable (p : Frame) {B : Barrier} {m : ℕ} {u v : ℝ}

private theorem exit_lower (ht : 0 ≤ pot p B (m+1) v) (hx : 0 ≤ part p B m v) :
    128 * unitCost p.β ≤ exitPrice p B m v := by
  have hf := factor_pos p.β
  have hq : 128 * unitCost p.β ≤ quote p.β (pot p B (m+1) v) :=
    le_mul_of_one_le_right (coeff_pos p.hb).le (Real.one_le_exp (by positivity))
  exact hq.trans (le_mul_of_one_le_right (quote_pos p.hb _).le
    (le_add_of_nonneg_right (by positivity)))

/-- The relative energy comparison survives the change of cutoff,
with enough room to force a new contact in the next unit interval. -/
theorem pay (hr : regular p B) (hm : m < p.J) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ span p.β + m) (hl : v-u ≤ span p.β) (hp : pot p B m u ≤ cap p.β / 2)
    {A : ℝ} (ha : 0 < A) (ha1 : A ≤ 1)
    (hg : ∀ z ∈ Icc u v, p.rate m z ≤ A)
    (hd : pot p B (m+1) v + part p B m v + 32 * span p.β * A ≤ pot p B m u)
    (he : p.h m v = B m)
    (hy : (u = 0 ∧ Real.exp (startCost p.β) * p.h m u < B m) ∨
      quote p.β (pot p B m u) * p.h m u < p.y m u) :
    unitCost p.β * B (m+1) < p.y (m+1) v ∧
    quote p.β (pot p B (m+1) v) * p.h (m+1) v < p.y (m+1) v := by
  have hz : v ∈ Icc 0 p.top := ⟨hu.trans huv.le, p.top_bound hm.le hv⟩
  have hlarge := exit_lower p (pot_nn p hr hz (m+1)) (part_nn p hr hm hz)
  have hR : 1 ≤ exitPrice p B m v := by linarith only [hlarge, unitCost_ge p.hb]
  have hs : exitPrice p B m v * Real.exp (2*A*(v-u)) ≤ quote p.β (pot p B m u) :=
    consume p.hb ha hl hd
  have hforce : exitPrice p B m v * p.h m v < p.y m v := by
    by_contra! h
    rcases hy with ⟨_,h0⟩ | hy
    · have hc : exitPrice p B m v ≤ ceiling p.β := by
        have hexp := Real.one_le_exp
          (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.le) (sub_nonneg.mpr huv.le))
        exact (le_mul_of_one_le_right (zero_le_one.trans hR) hexp).trans
          (hs.trans (quote_cap p.hb hp))
      have hh := (p.transport hu huv hz.2 zero_lt_one hR (fun z h' => (hg z h').trans ha1) h).2
      rw [he] at hh
      exact h0.not_ge (hh.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (initial_cost p.hb hR hc (sub_pos.mpr huv) hl)) (p.h_nn m u)))
    · exact hy.not_ge ((p.transport hu huv hz.2 ha hR hg h).1.trans
        (mul_le_mul_of_nonneg_right hs (p.h_nn m u)))
  have hj := p.jump_y hm hz
  rw [he] at hforce
  constructor
  · have hunit := zero_lt_one.trans_le (unitCost_ge p.hb)
    have hB := hr.1 m hm.le
    have hbound := mul_le_mul_of_nonneg_left (hr.2 m hm).2 hunit.le
    linarith only [hbound, hj, hforce, mul_le_mul_of_nonneg_right hlarge hB.le, mul_pos hunit hB]
  · have hdiff := diff_le p hr hm hz hv
    rw [Frame.diff, he] at hdiff
    have hcomp : 32 * p.h (m+1) v ≤ (1 + 32 * factor p.β * part p B m v) * B m := by
      linarith only [hdiff]
    have hq := mul_le_mul_of_nonneg_left hcomp (quote_pos p.hb (pot p B (m+1) v)).le
    unfold exitPrice at hforce
    linarith only [hq, hj, hforce]

end DSQG.Adaptive
