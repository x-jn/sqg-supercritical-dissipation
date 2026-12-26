/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Floor

/-!
# Eliminating the witness cutoff

The comparison uses the square root of the radial ratio, then raises
it to the tenth power. The terminal observation is a convergent series.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder
open Endpoint (scale scale_ge)
open Cascade.Wide (v5 w5 Z5_sum_l2)

def logWeight (N : ℝ) (k : Mode) :=
  if k = 0 then 0 else
    (16 + 2 * (Real.log N - Real.log (min (radius k) N)))^10 *
      min (radius k) N ^ 5 / radius k

private theorem twice_log_two : (1:ℝ) ≤ 2 * Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h
  linarith only [h]

private theorem log_scale {i J : ℕ} (hi : i ≤ J) :
    base i ≤ 16 + 2 * (Real.log (scale J) - Real.log (scale (J-i))) := by
  rw [base,scale,scale,Real.log_pow,Real.log_pow,Nat.cast_sub hi]
  linarith only [mul_le_mul_of_nonneg_left twice_log_two (Nat.cast_nonneg (α:=ℝ) i)]

private theorem log_shift {M R N : ℝ} (hm : 0 < M) (hmr : M ≤ R) (hrn : R ≤ N) :
    (16 + 2 * (Real.log N - Real.log M))^10 * M^5 ≤
    (16 + 2 * (Real.log N - Real.log R))^10 * R^5 := by
  have hr := hm.trans_le hmr
  have hn := hr.trans_le hrn
  have hx := Real.log_le_log hr hrn
  have hy := Real.log_le_log hm hmr
  have hs := Real.sqrt_pos.mpr (div_pos hr hm)
  have hsq := Real.sq_sqrt (div_pos hr hm).le
  have he := Real.log_le_sub_one_of_pos hs
  have hl : 2 * Real.log (Real.sqrt (R/M)) = Real.log R - Real.log M := by
    rw [← Real.log_div hr.ne' hm.ne',← hsq,Real.log_pow]
    norm_num
  have hf : 1 ≤ Real.sqrt (R/M) := by linarith only [he,hl,hy]
  have hle : 16 + 2 * (Real.log N - Real.log M) ≤
      (16 + 2 * (Real.log N - Real.log R)) * Real.sqrt (R/M) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hf),he,hl,hf]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by linarith only [hx,hy]) hle 10) (pow_pos hm 5).le).trans_eq ?_
  rw [mul_pow,mul_assoc,show (10:ℕ) = 2*5 by rfl, pow_mul (Real.sqrt _),hsq,← mul_pow,
    div_mul_cancel₀ _ hm.ne']

theorem logWeight_ge {i J : ℕ} (hi : i ≤ J) (k : Mode) :
    base i^10 * v5 (scale (J-i)) k ≤ logWeight (scale J) k := by
  by_cases hk : k = 0
  · have hs := scale_ge (J-i)
    simp [logWeight,hk,v5,w5,min_eq_left (zero_le_one.trans hs)]
  let M := scale (J-i)
  let N := scale J
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hm : 0 < M := zero_lt_one.trans_le (scale_ge _)
  have hmn : M ≤ N :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le J i)
  have hi' : base i ≤ 16 + 2 * (Real.log N - Real.log M) := log_scale hi
  rw [logWeight,ite_eq_right hk,v5,w5,← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (mul_nonneg (pow_pos (base_pos _) _).le
      (pow_pos (lt_min hr hm) _).le) hr (le_max_left _ _)).trans ?_
  apply div_le_div_of_nonneg_right _ hr.le
  rcases le_total (radius k) M with h|h
  · rw [min_eq_left h,min_eq_left (h.trans hmn)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (base_pos i).le ?_ _) (pow_pos hr _).le
    linarith only [hi',Real.log_le_log hr h]
  rw [min_eq_right h]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (base_pos i).le hi' _) (pow_pos hm _).le).trans
    (log_shift hm (le_min h hmn) (min_le_right _ _))

theorem logWeight_le {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    0 ≤ logWeight N k ∧ logWeight N k ≤ (16+2*Real.log N)^10 * N^5 := by
  have hn := zero_lt_one.trans_le hN
  have hl := Real.log_nonneg hN
  by_cases hk : k = 0
  · rw [logWeight,ite_eq_left hk]
    exact ⟨le_rfl,by positivity⟩
  have hr := one_le_radius hk
  have hm := le_min hr hN
  have hp := zero_lt_one.trans_le hm
  have hs := Real.log_le_log hp (min_le_right (radius k) N)
  have h0 : 0 ≤ 16 + 2 * (Real.log N - Real.log (min (radius k) N)) := by linarith only [hs]
  rw [logWeight,ite_eq_right hk]
  have h1 := mul_nonneg (pow_nonneg h0 10) (pow_nonneg hp.le 5)
  refine ⟨div_nonneg h1 (zero_le_one.trans hr),(div_le_self h1 hr).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ h0 (by linarith only [Real.log_nonneg hm]) 10)
    (pow_le_pow_left₀ hp.le (min_le_right _ _) 5) (pow_nonneg hp.le 5) (by positivity)

theorem log_series {b : Field} (hb : Summable (fun k => ‖b k‖^2)) {N : ℝ} (hn : 1 ≤ N) :
    Summable (fun k => logWeight N k * ‖b k‖^2) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (logWeight_le hn k).1 (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (logWeight_le hn k).2 (sq_nonneg _))
    (hb.mul_left _)

theorem peak.series {β ν c : ℝ} {J : ℕ} {b : Field} (hp : peak β ν c J b)
    (hb : Summable (fun k => ‖b k‖^2)) :
    ∃ e : ℝ, HasSum (fun k => logWeight (scale J) k * ‖b k‖^2) e ∧
      c * (ν * (scale J)^β)^2 ≤ e := by
  obtain ⟨i,hi,h⟩ := hp
  have he := (log_series hb (scale_ge J)).hasSum
  refine ⟨_,he,h.trans (hasSum_le ?_ ((Z5_sum_l2 (scale_ge (J-i)) hb).mul_left (base i^10)) he)⟩
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (logWeight_ge hi k) (sq_nonneg _)

end DSQG.Ladder
