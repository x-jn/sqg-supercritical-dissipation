/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Flux.Series

/-! # Summable estimates for symmetrized pairs in the cutoff flux -/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.FluxData

private lemma action_product (a : Field) (N : ℝ) (k p : Mode) :
    |action N a k p| ≤
      (|cap N k - cap N (k-p)| * |coupling p (k-p)|) *
        (amplitude N a k * ‖a p‖ * ‖a (k-p)‖) := by
  unfold action pair interaction amplitude
  rw [abs_mul, abs_mul, abs_of_nonneg (cap_nonneg N k)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
    (mul_nonneg (cap_nonneg _ _) (abs_nonneg _))).trans_eq ?_
  rw [norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

private lemma high_bound {N : ℝ} (hN : 2 ≤ N) (a : Field) (k p : Mode)
    (h : 1 < max (radius p) (radius (k-p))) :
    |action N a k p| ≤ 512 * budget N a k p := by
  have hcomm := cap_comm hN p (k-p) h
  rw [add_sub_cancel] at hcomm
  have ham : 0 ≤ amplitude N a k := mul_nonneg (cap_nonneg _ _) (norm_nonneg _)
  refine (action_product a N k p).trans
    ((mul_le_mul_of_nonneg_right hcomm
      (show 0 ≤ amplitude N a k * ‖a p‖ * ‖a (k-p)‖ by positivity)).trans ?_)
  unfold budget
  by_cases hp : radius p ≤ radius (k-p)
  · rw [ite_eq_left hp, min_eq_left hp, max_eq_right hp]
    rw [max_eq_right hp] at h
    refine (ordered_charge N a (k := k) (zero_lt_one.trans h) hp).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (add_nonneg (charge_nonneg _ _ _ _) (charge_nonneg _ _ _ _)))
      (by norm_num)
  · have hq := le_of_not_ge hp
    rw [ite_eq_right hp, min_eq_right hq, max_eq_left hq, mul_right_comm (amplitude N a k)]
    rw [max_eq_left hq] at h
    refine (ordered_charge N a (k := k) (zero_lt_one.trans h) hq).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_nonneg (charge_nonneg _ _ _ _) (charge_nonneg _ _ _ _)))
      (by norm_num)

/-- The input exchange is essential when neither input has positive cap. -/
lemma pair_estimate {N : ℝ} (hN : 2 ≤ N) {a : Field} (ha : RealMeanZero a) (k p : Mode) :
    |action N a k p + action N a k (k-p)| ≤ 1024 * budget N a k p := by
  rcases lt_or_ge 1 (max (radius p) (radius (k-p))) with h|h
  · have h₁ := high_bound hN a k p h
    have h₂ := high_bound hN a k (k-p) (by rwa [sub_sub_cancel,max_comm])
    rw [budget_symm] at h₂
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  · rw [low_cancel N ha h, abs_zero]
    unfold budget
    exact mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (charge_nonneg _ _ _ _) (charge_nonneg _ _ _ _))
        (add_nonneg (charge_nonneg _ _ _ _) (charge_nonneg _ _ _ _)))

private lemma abs_sum_le {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (h : ∀ i, |f i| ≤ g i) : |x| ≤ y :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

/-- The estimate before inserting any bound on the frequency-dependent gradient. -/
theorem flux_by_charge {N : ℝ} (hN : 2 ≤ N) {a : Field} (ha : Datum a)
    {L : ℝ} (hs : HasSum (fun v : Mode × Mode => charge N a v.1 v.2) L) :
    |flux N a| ≤ 2048 * L := by
  have h := abs_sum_le (sym_total ha N) ((budget_total hs).mul_left 1024)
    (fun v => pair_estimate hN ha.1 v.1 v.2)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]

end DSQG.Endpoint.FluxData
