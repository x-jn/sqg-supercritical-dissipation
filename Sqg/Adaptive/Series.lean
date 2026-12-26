/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.WeightDefs
public import Sqg.Adaptive.Cauchy
public import Sqg.Adaptive.Kernel

/-!
# A single convergent series for all logarithmic exponents above three

At a fixed cutoff the kernel is bounded, so square summability suffices
even for a terminal trace. Monotonicity in the logarithmic exponent extends
the estimate from exponents in (3,4] to all exponents above three.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive

open Endpoint (scale scale_ge)
open Ladder (base)
open Cascade.Wide (v5 Z5_sum_l2)

namespace Series

theorem kernel_mono {r q N : ℝ} (hrq : r ≤ q) (hN : 1 ≤ N) (k : Mode) :
    logKernel r N k ≤ logKernel q N k := by
  by_cases hk : k = 0
  · simp [logKernel,hk]
  have hm := zero_lt_one.trans_le (le_min (one_le_radius hk) hN)
  have hs := Real.log_le_log hm (min_le_right (radius k) N)
  unfold logKernel
  simp only [ite_eq_right hk]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hs]) hrq)
      (pow_nonneg hm.le _)) (radius_nonneg k)

theorem kernel_bounds {q N : ℝ} (hq : 0 ≤ q) (hN : 1 ≤ N) (k : Mode) :
    0 ≤ logKernel q N k ∧ logKernel q N k ≤ (16+2*Real.log N)^q * N^5 := by
  have hn := zero_lt_one.trans_le hN
  have hl := Real.log_nonneg hN
  by_cases hk : k = 0
  · rw [logKernel,ite_eq_left hk]
    exact ⟨le_rfl,by positivity⟩
  have hr := one_le_radius hk
  have hm := le_min hr hN
  have hp := zero_lt_one.trans_le hm
  have hs := Real.log_le_log hp (min_le_right (radius k) N)
  have h0 : 0 ≤ 16 + 2 * (Real.log N - Real.log (min (radius k) N)) := by linarith only [hs]
  rw [logKernel,ite_eq_right hk]
  have h1 := mul_nonneg (Real.rpow_nonneg h0 q) (pow_nonneg hp.le 5)
  refine ⟨div_nonneg h1 (zero_le_one.trans hr),(div_le_self h1 hr).trans ?_⟩
  exact mul_le_mul (Real.rpow_le_rpow h0 (by linarith only [Real.log_nonneg hm]) hq)
    (pow_le_pow_left₀ hp.le (min_le_right _ _) 5) (pow_nonneg hp.le 5) (by positivity)

theorem kernel_series {q N : ℝ} (hq : 0 ≤ q) (hN : 1 ≤ N)
    {a : Field} (ha : Summable (fun k => ‖a k‖^2)) :
    Summable (fun k => logKernel q N k * ‖a k‖^2) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (kernel_bounds hq hN k).1 (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (kernel_bounds hq hN k).2 (sq_nonneg _))
    (ha.mul_left _)

theorem layered_series (q : ℝ) (J : ℕ) {a : Field} (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => lifted q J k * ‖a k‖^2) (layered q J a) := by
  unfold lifted layered
  simp only [Finset.sum_mul,mul_assoc]
  refine hasSum_sum (f := fun i k => (base i)^q * (v5 (scale (J-i)) k * ‖a k‖^2)) ?_
  intro i _
  exact (Z5_sum_l2 (scale_ge (J-i)) ha).mul_left _

end Series

theorem pulse_series {q : ℝ} (hq : 3 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (a : Field), Summable (fun k => ‖a k‖^2) →
      ∃ e : ℝ, HasSum (fun k => logKernel q (scale J) k * ‖a k‖^2) e ∧
        pulse J a ^ 2 ≤ C * e := by
  let r := min q 4
  have hr : 3 < r := lt_min hq (by norm_num)
  obtain ⟨C,hC,hpulse⟩ := pulse_sq hr
  refine ⟨C*128,by positivity,?_⟩
  intro J a ha
  have he := (Series.kernel_series (by linarith only [hq] : 0 ≤ q) (scale_ge J) ha).hasSum
  refine ⟨_,he,(hpulse J a).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (hasSum_le ?_ (Series.layered_series r J ha) (he.mul_left 128)) hC.le
  intro k
  have hk := (kernel_bound hr (min_le_right _ _) J k).trans
    (mul_le_mul_of_nonneg_left (Series.kernel_mono (min_le_left _ _) (scale_ge J) k)
      (by norm_num))
  exact (mul_le_mul_of_nonneg_right hk (sq_nonneg ‖a k‖)).trans_eq (mul_assoc _ _ _)

end DSQG.Adaptive
