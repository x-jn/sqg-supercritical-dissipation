/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs

/-!
# Derivatives of the sums of adjacent differences

The integrating factor in each summand cancels the contribution of the
compactly supported dissipative weight. All remaining fluxes are bounded
using the gradient at the largest cutoff of the current index interval.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive

open Set Ladder

variable (p : Frame) {B : Barrier} {m i : ℕ} {z : ℝ}

private theorem part_cont (B : Barrier) (i : ℕ) : ContinuousOn (part p B i) (Icc 0 p.top) := by
  have hd : ContinuousOn (p.diff i) (Icc 0 p.top) :=
    (p.h_cont (i+1)).sub ((p.h_cont i).div_const 32)
  exact (ContinuousOn.mul (by fun_prop) hd).div_const (B i)

theorem bill_cont (B : Barrier) (m : ℕ) : ContinuousOn (bill p B m) (Icc 0 p.top) := by
  unfold bill
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (part_cont p B i)

theorem fee_cont (B : Barrier) (m : ℕ) : ContinuousOn (feePart p B m) (Icc 0 p.top) := by
  unfold feePart
  exact continuousOn_finsetSum _ fun i _ => (part_cont p B i).div_const _

theorem remain_cont (B : Barrier) (m : ℕ) : ContinuousOn (remain p B m) (Icc 0 p.top) := by
  unfold remain
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (part_cont p B i)

private theorem rate_pos_or_zero (m : ℕ) (z : ℝ) : 0 ≤ p.rate m z := by
  have hg : 0 ≤ Cascade.grad (p.M m) (p.path z) := by
    apply tsum_nonneg
    intro k
    apply mul_nonneg _ (norm_nonneg _)
    unfold Cascade.low
    split
    · exact radius_nonneg _
    · exact le_rfl
  exact div_nonneg (mul_nonneg (by norm_num) hg) p.K_pos.le

private theorem rate_decreasing (hmi : m ≤ i) (hz : z ∈ Icc 0 p.top) :
    p.rate i z ≤ p.rate m z := by
  have hm : p.M i ≤ p.M m :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le_sub_left hmi p.J)
  have hg := Difference.grad_le (p.path_datum hz).2 hm
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) p.K_pos.le

private theorem part_slope (hr : regular p B) (hmi : m ≤ i) (hi : i < p.J)
    (hz : z ∈ Ioo 0 p.top) :
    HasDerivAt (part p B i) (deriv (part p B i) z) z ∧
    deriv (part p B i) z ≤ p.rate m z * ((p.h (i+1) z + p.h i z / 32) / B i) := by
  obtain ⟨d,hd,hle⟩ := p.diff_deriv hi hz
  change d ≤ speed p i * p.diff i z + p.rate i z * (p.h (i+1) z + p.h i z / 32) at hle
  have he : HasDerivAt (fun s => Real.exp (-(speed p i) * s))
      (Real.exp (-(speed p i) * z) * -(speed p i)) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (-(speed p i))).exp
  have hp : HasDerivAt (part p B i)
      ((Real.exp (-(speed p i) * z) * -(speed p i) * p.diff i z +
        Real.exp (-(speed p i) * z) * d) / B i) z :=
    (he.mul hd).div_const (B i)
  rw [hp.deriv]
  refine ⟨hp, ?_⟩
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hr.1 i hi.le).le
  have hs : 0 ≤ speed p i := mul_nonneg (by norm_num)
    (div_nonneg (Real.rpow_nonneg (p.M_pos i).le _) (Real.rpow_nonneg p.N_pos.le _))
  have h₀ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hz.1.le)
  have h₁ : 0 ≤ p.h (i+1) z + p.h i z / 32 :=
    add_nonneg (p.h_nn _ _) (div_nonneg (p.h_nn _ _) (by norm_num))
  have h₂ : d - speed p i * p.diff i z ≤ p.rate m z * (p.h (i+1) z + p.h i z / 32) := by
    linarith only [hle, mul_le_mul_of_nonneg_right
      (rate_decreasing p hmi (Ioo_subset_Icc_self hz)) h₁]
  linarith only [mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(speed p i) * z)).le,
    mul_le_mul_of_nonneg_right h₀ (mul_nonneg (rate_pos_or_zero p m z) h₁)]

/-- The shift by one includes the last index and discards the first one. -/
private theorem adjacent_sum (hr : regular p B) (hm : m ≤ p.J)
    (hs : (∑ i ∈ Finset.Icc m p.J, p.h i z / B i) ≤ 2) :
    (∑ i ∈ Finset.Ico m p.J, (p.h (i+1) z + p.h i z / 32) / B i) ≤ 8 := by
  let f (i : ℕ) := p.h i z / B i
  have hnn (i : ℕ) (hi : i ≤ p.J) : 0 ≤ f i := div_nonneg (p.h_nn i z) (hr.1 i hi).le
  have hcur : (∑ i ∈ Finset.Ico m p.J, f i) ≤ 2 := by
    refine (le_add_of_nonneg_right (hnn p.J le_rfl)).trans ?_
    rw [← Finset.sum_Ico_succ_top hm, Finset.Ico_add_one_right_eq_Icc]
    exact hs
  have hnext : (∑ i ∈ Finset.Ico m p.J, f (i+1)) ≤ 2 := by
    rw [Finset.sum_Ico_add' f m p.J 1, Finset.Ico_add_one_right_eq_Icc]
    have hsub : Finset.Icc (m+1) p.J ⊆ Finset.Icc m p.J := by
      intro i hi
      obtain ⟨hmi,hi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨(Nat.le_succ m).trans hmi,hi⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hnn i (Finset.mem_Icc.mp hi).2)).trans hs
  calc
    _ ≤ ∑ i ∈ Finset.Ico m p.J, (2 * f (i+1) + (1/32) * f i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hij := (Finset.mem_Ico.mp hi).2
        have hratio : p.h (i+1) z / B i ≤ 2 * f (i+1) := by
          unfold f
          rw [← mul_div_assoc, div_le_div_iff₀ (hr.1 i hij.le) (hr.1 _ hij)]
          linarith only [mul_le_mul_of_nonneg_left (hr.2 i hij).2 (p.h_nn (i+1) z)]
        rw [add_div]
        exact add_le_add hratio (le_of_eq (by unfold f; ring))
    _ ≤ 8 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith only [hcur, hnext]

private theorem weighted (hr : regular p B) (hm : m ≤ p.J) (hz : z ∈ Ioo 0 p.top)
    (hs : (∑ i ∈ Finset.Icc m p.J, p.h i z / B i) ≤ 2)
    (w : ℕ → ℝ) (hw : ∀ i, m ≤ i → w i ∈ Icc 0 2) :
    ∃ d, HasDerivAt (fun x => ∑ i ∈ Finset.Ico m p.J, w i * part p B i x) d z ∧
      d ≤ 16 * p.rate m z := by
  let d (i : ℕ) := w i * deriv (part p B i) z
  refine ⟨∑ i ∈ Finset.Ico m p.J, d i, ?_, ?_⟩
  · refine HasDerivAt.fun_sum (A := fun i x => w i * part p B i x) (A' := d) ?_
    intro i hi
    obtain ⟨hmi,hij⟩ := Finset.mem_Ico.mp hi
    exact (part_slope p hr hmi hij hz).1.const_mul _
  have hr0 := rate_pos_or_zero p m z
  calc
    _ ≤ ∑ i ∈ Finset.Ico m p.J, 2 * p.rate m z *
          ((p.h (i+1) z + p.h i z / 32) / B i) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hmi,hij⟩ := Finset.mem_Ico.mp hi
        rw [mul_assoc]
        have hq : 0 ≤ (p.h (i+1) z + p.h i z / 32) / B i :=
          div_nonneg (add_nonneg (p.h_nn _ _) (div_nonneg (p.h_nn _ _) (by norm_num)))
            (hr.1 i hij.le).le
        exact (mul_le_mul_of_nonneg_left (part_slope p hr hmi hij hz).2 (hw i hmi).1).trans
          (mul_le_mul_of_nonneg_right (hw i hmi).2 (mul_nonneg hr0 hq))
    _ ≤ 16 * p.rate m z := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (adjacent_sum p hr hm hs)
          (mul_nonneg (by norm_num) hr0)).trans_eq (by ring)

private theorem coefficient {x : ℝ} (hx : 0 ≤ x) (hi : x ≤ (i:ℝ)+1) :
    2 - x / ((i:ℝ)+1) ∈ Icc (0:ℝ) 2 := by
  have hh : 0 < (i:ℝ)+1 := by positivity
  exact ⟨sub_nonneg.mpr (((div_le_one hh).mpr hi).trans (by norm_num)),
    sub_le_self _ (div_nonneg hx hh.le)⟩

/-- A common derivative bound for the three finite weighted sums. -/
theorem derivatives (hr : regular p B) (hm : m ≤ p.J) (hz : z ∈ Ioo 0 p.top)
    (hs : (∑ i ∈ Finset.Icc m p.J, p.h i z / B i) ≤ 2) :
    (∃ d, HasDerivAt (bill p B m) d z ∧ d ≤ 16 * p.rate m z) ∧
    (∃ d, HasDerivAt (feePart p B m) d z ∧ d ≤ 16 * p.rate m z) ∧
    (∃ d, HasDerivAt (remain p B m) d z ∧ d ≤ 16 * p.rate m z) := by
  refine ⟨weighted p hr hm hz hs (fun i => 2 - (m:ℝ) / ((i:ℝ)+1)) ?_, ?_,
    weighted p hr hm hz hs (fun i => 2 - ((m:ℝ)+1) / ((i:ℝ)+1)) ?_⟩
  · intro i hi
    exact coefficient (Nat.cast_nonneg m) ((Nat.cast_le.mpr hi).trans
      (le_add_of_nonneg_right zero_le_one))
  · have hw (i : ℕ) (_ : m ≤ i) : 1 / ((i:ℝ)+1) ∈ Icc (0:ℝ) 2 := by
      have hi : 1 ≤ (i:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact ⟨by positivity, ((div_le_one (by positivity)).mpr hi).trans (by norm_num)⟩
    unfold feePart
    simpa only [one_div, inv_mul_eq_div] using
      weighted p hr hm hz hs (fun i => 1 / ((i:ℝ)+1)) hw
  · intro i hi
    exact coefficient (by positivity) (add_le_add_left (Nat.cast_le.mpr hi) 1)

end DSQG.Adaptive
