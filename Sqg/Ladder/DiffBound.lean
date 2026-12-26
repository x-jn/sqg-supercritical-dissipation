/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Margin
public import Sqg.Ladder.Gradient
public import Sqg.Ladder.Difference

/-!
# The error incurred when lowering a cutoff

We use the compact support of the weight difference in the dissipative
term. Bounding both terms separately there would lose this estimate.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder
open Set
open Cascade.Wide (span)

private theorem compare_affine {v a b : ℝ} {D : ℝ → ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ContinuousOn D (Icc 0 v))
    (hd : ∀ z ∈ Ioo 0 v, ∃ d, HasDerivAt D d z ∧ d ≤ a * D z + b) :
    D v ≤ Real.exp (a*v) * (D 0 + b*v) := by
  let F (z : ℝ) := Real.exp (-(a*z)) * D z - b*z
  have hc' : ContinuousOn F (Icc 0 v) :=
    (ContinuousOn.mul (by fun_prop) hc).sub (by fun_prop)
  have hdec (z : ℝ) (hz : z ∈ Ioo 0 v) :
      ∃ d, HasDerivAt F d z ∧ d ≤ 0 := by
    obtain ⟨d,hz',hle⟩ := hd z hz
    refine ⟨_,(((hasDerivAt_id' z).const_mul a).neg.exp.mul hz').sub
      ((hasDerivAt_id' z).const_mul b),?_⟩
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hz.1.le))
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(a*z))).le,
      mul_le_mul_of_nonneg_right he hb]
  have hmono : AntitoneOn F (Icc 0 v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc'
    · rw [interior_Icc]
      intro z hz
      obtain ⟨_,hd',_⟩ := hdec z hz
      exact hd'.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      obtain ⟨_,hd',hle⟩ := hdec z hz
      rwa [hd'.deriv]
  have h := hmono (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  simp only [F,mul_zero,Real.exp_zero,inv_one,one_mul,sub_zero,
    Real.exp_neg,sub_le_iff_le_add] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

namespace Frame

variable (p : Frame) {δ : ℝ} {i m : ℕ} {v : ℝ}

def quiet (δ : ℝ) : Prop :=
  ∀ i ≤ p.J, p.h i 0 ≤ margin (tolerance p.β δ) i

theorem holds.lower {p : Frame} {δ z : ℝ} {i m : ℕ}
    (hh : p.holds δ m z) (hmi : m ≤ i) : p.holds δ i z :=
  fun j hj => hh j ⟨hmi.trans hj.1,hj.2⟩

theorem diff_bound (hd : small p.β δ) (hq : p.quiet δ) (hi : i < p.J)
    (hv : 0 ≤ v) (hv' : v ≤ span p.β + i)
    (hh : ∀ z ∈ Icc 0 v, p.holds δ i z) :
    p.diff i v ≤ fee i * bar δ i := by
  have ht : v ≤ p.top := by
    unfold top
    linarith only [hv',(Nat.cast_le.mpr hi.le : (i:ℝ) ≤ p.J)]
  let a := 2 * ((p.M i)^p.β / p.N^p.β)
  let b := 2 * budget δ i * bar δ i
  have hn := Real.rpow_pos_of_pos p.N_pos p.β
  have ha : 0 < a := mul_pos (by norm_num) (div_pos (Real.rpow_pos_of_pos (p.M_pos i) _) hn)
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) (budget_pos hd.1 _)) (bar_pos hd.1 _)
  have hc : ContinuousOn (p.diff i) (Icc 0 v) :=
    ((p.h_cont (i+1)).sub ((p.h_cont i).div_const _)).mono (Icc_subset_Icc_right ht)
  have h : p.diff i v ≤ Real.exp (a*v) * (p.diff i 0 + b*v) := by
    apply compare_affine hv ha.le hb.le hc
    intro z hz
    have hz' : z ∈ Ioo 0 p.top := ⟨hz.1,hz.2.trans_le ht⟩
    obtain ⟨d,hder,hd'⟩ := p.diff_deriv hi hz'
    have hx := hh z (Ioo_subset_Icc_self hz)
    refine ⟨d,hder,hd'.trans (add_le_add le_rfl ?_)⟩
    have hg := p.rate_bound hd.1 hi.le (Ioo_subset_Icc_self hz') hx
    have hh₁ : p.h (i+1) z + p.h i z / 32 ≤ 2 * bar δ i := by
      linarith only [hx (i+1) ⟨Nat.le_succ _,hi⟩,hx i ⟨le_rfl,hi.le⟩,
        (bar_adjacent hd.1 i).2,bar_pos hd.1 i]
    have hpos := add_nonneg (p.h_nn (i+1) z) (div_nonneg (p.h_nn i z) (by norm_num : (0:ℝ) ≤ 32))
    exact (mul_le_mul hg hh₁ hpos (budget_pos hd.1 _).le).trans_eq (by unfold b; ring)
  have htime : a*v ≤ 2 * span p.β := by
    refine (mul_le_mul_of_nonneg_left hv' ha.le).trans ?_
    unfold a
    rw [mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀' hn).mpr (p.clock_bound i hi.le)) (by norm_num)
  have hi₀ : p.diff i 0 ≤ margin (tolerance p.β δ) (i+1) :=
    (sub_le_self _ (div_nonneg (p.h_nn i 0) (by norm_num : (0:ℝ) ≤ 32))).trans (hq _ hi)
  refine h.trans ((mul_le_mul (Real.exp_le_exp.mpr htime)
    (add_le_add hi₀ (mul_le_mul_of_nonneg_left hv' hb.le))
    (add_nonneg (p.diff_nonneg hi ⟨le_rfl, hv.trans ht⟩) (mul_nonneg hb.le hv))
    (Real.exp_pos _).le).trans (margin_diff p.hb hd i))

theorem below_next (hd : small p.β δ) (hq : p.quiet δ) (hi : i < p.J)
    (hv : 0 ≤ v) (hv' : v ≤ span p.β + i)
    (hh : ∀ z ∈ Icc 0 v, p.holds δ i z) :
    p.h (i+1) v < bar δ (i+1) := by
  have he := p.diff_bound hd hq hi hv hv' hh
  unfold diff at he
  linarith only [he,hh v (right_mem_Icc.mpr hv) i ⟨le_rfl,hi.le⟩,
    mul_le_mul_of_nonneg_right (fee_le i) (bar_pos hd.1 i).le,
    (bar_adjacent hd.1 i).1,bar_pos hd.1 i]

theorem below_all (hd : small p.β δ) (hq : p.quiet δ)
    (hv : 0 ≤ v) (hv' : v ≤ span p.β + m)
    (hh : ∀ z ∈ Icc 0 v, p.holds δ m z) :
    ∀ j ∈ Icc (m+1) p.J, p.h j v < bar δ j := by
  rintro (_|i) hi
  · have := hi.1; omega
  have hm := Nat.le_of_succ_le_succ hi.1
  exact p.below_next hd hq hi.2 hv
    (hv'.trans (add_le_add le_rfl (Nat.cast_le.mpr hm))) (fun z hz => (hh z hz).lower hm)

end Frame
end DSQG.Ladder
