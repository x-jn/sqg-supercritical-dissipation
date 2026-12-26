/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideExample

/-!
# Strictness of the independent observation power

At β=3/4 the floor with σ=β holds for this field at every dyadic radius
at least two and its normalized left side diverges to infinity.
The floor with σ=1/4 fails along the squared support radii.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide.Example

open Set Filter
open Endpoint (scale scale_ge)
open scoped Topology

variable {M X : ℝ}

private theorem one_mode (hM : 1 ≤ M) (j : ℕ) :
    M * (Power.v target M (mode j) * ‖datum (mode j)‖^2) ≤ Power.U target M datum := by
  have hp := zero_lt_one.trans_le hM
  have hs := (Power.Sum.zSum (by norm_num [target] : target ≤ 1) hM square_sum)
  exact mul_le_mul_of_nonneg_left
    (hs.summable.le_tsum (mode j) (fun k _ =>
      mul_nonneg (Power.Sum.vpos target hp k) (sq_nonneg _))) hp.le

private theorem from_low (j : ℕ) (h : R j ≤ M) (h' : M ≤ R j ^ ((9:ℝ)/4)) :
    M^(target+1/64) ≤ Power.U target M datum := by
  have hr := R_pos j
  have hp := hr.trans_le h
  refine le_trans ?_ (one_mode ((R_ge j).trans h) j)
  rw [square (mem_mode j),Power.v,Power.w,radius_mode,min_eq_left h,max_eq_right h,
    ← mul_assoc,mul_div_cancel₀ _ hp.ne',← Real.rpow_add hr]
  refine (Real.rpow_le_rpow hp.le h' (by norm_num [target] : 0 ≤ target+1/64)).trans ?_
  rw [← Real.rpow_mul hr.le]
  exact Real.rpow_le_rpow_of_exponent_le (R_ge j) (by norm_num [target])

private theorem from_high (j : ℕ) (h : R j ^ ((9:ℝ)/4) ≤ M) (h' : M ≤ R (j+1)) :
    M^(target+1/64) ≤ Power.U target M datum := by
  have hr := R_pos j
  have hr' := R_pos (j+1)
  have hm := (Real.one_le_rpow (R_ge j) (by norm_num : (0:ℝ) ≤ 9/4)).trans h
  have hp := zero_lt_one.trans_le hm
  have h1 : R (j+1) ^ ((5:ℝ)/2) ≤ M ^ ((7:ℝ)/2-1/64) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 7/2-1/64))
    rw [R_succ,← Real.rpow_natCast_mul hr.le,← Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow_of_exponent_le (R_ge j) (by norm_num)
  refine le_trans ?_ (one_mode hm (j+1))
  rw [square (mem_mode (j+1)),Power.v,Power.w,radius_mode,min_eq_right h',max_eq_left h']
  calc
    _ ≤ M^(target+1/64) * (M ^ ((7:ℝ)/2-1/64) / R (j+1)^((5:ℝ)/2)) :=
      le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr h1)
    _ = M ^ ((17:ℝ)/4) / R (j+1)^((5:ℝ)/2) := by
      rw [← mul_div_assoc,← Real.rpow_add hp,show target+1/64+(7/2-1/64) = 17/4 by norm_num [target]]
    _ = _ := by
      rw [show (17:ℝ)/4 = 1+(4-target) by norm_num [target],Real.rpow_add hp,Real.rpow_one,
        show (5:ℝ)/2 = 1+3/2 by norm_num, Real.rpow_add hr',Real.rpow_one,
        show -(3:ℝ)/2 = -(3/2) by ring,Real.rpow_neg hr'.le]
      ring

theorem improved_bound (J : ℕ) (hJ : 1 ≤ J) :
    (scale J)^(target+1/64) ≤ Power.U target (scale J) datum := by
  obtain ⟨j,h,h'⟩ := exists_nat_pow_near hJ (by decide : (1:ℕ) < 3)
  have h1 : R j ≤ scale J := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  have h2 : scale J ≤ R (j+1) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h'.le
  rcases le_total (scale J) (R j ^ ((9:ℝ)/4)) with hM|hM
  · exact from_low j h1 hM
  · exact from_high j hM h2

theorem original_bound (J : ℕ) (hJ : 1 ≤ J) :
    (scale J)^target ≤ Power.U target (scale J) datum :=
  (Real.rpow_le_rpow_of_exponent_le (scale_ge J)
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/64))).trans (improved_bound J hJ)

theorem original_growth :
    Tendsto (fun j => Power.U target (scale j) datum / (scale j)^target) atTop atTop := by
  have h : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).comp h)
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hp := zero_lt_one.trans_le (scale_ge j)
  rw [Function.comp_apply,le_div_iff₀' (Real.rpow_pos_of_pos hp _),← Real.rpow_add hp]
  exact improved_bound j hj

private theorem low_weight (hX : 1 ≤ X) (k : Mode) (hk : 0 < radius k) (h : radius k ≤ X) :
    X^2 * Power.v (1/4) (X^2) k ≤
      (X^2)^((5:ℝ)/4) * X^(-(1:ℝ)/10) * radius k ^ ((7:ℝ)/5) := by
  have hp := zero_lt_one.trans_le hX
  have hM := h.trans (le_self_pow₀ hX (by norm_num : (2:ℕ) ≠ 0))
  rw [Power.v,Power.w,min_eq_left hM,max_eq_right hM,mul_div_cancel₀ _ (by positivity : X^2 ≠ 0)]
  calc
    _ = radius k ^ ((47:ℝ)/20) * radius k ^ ((7:ℝ)/5) := by
      rw [← Real.rpow_add hk]; norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_add hp]
      exact (Real.rpow_le_rpow hk.le h (by norm_num : (0:ℝ) ≤ 47/20)).trans
        (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))

private theorem high_weight (hX : 1 ≤ X) (k : Mode) (h : X^3 ≤ radius k) :
    X^2 * Power.v (1/4) (X^2) k ≤
      (X^2)^((5:ℝ)/4) * X^(-(1:ℝ)/10) * radius k ^ ((7:ℝ)/5) := by
  have hp := zero_lt_one.trans_le hX
  have hr := (pow_pos hp 3).trans_le h
  have hM := (pow_le_pow_right₀ hX (by norm_num : (2:ℕ) ≤ 3)).trans h
  rw [Power.v,Power.w,min_eq_right hM,max_eq_left hM,← mul_div_assoc,div_le_iff₀ hr,
    mul_assoc (_ * X^(-(1:ℝ)/10)) _ (radius k),← Real.rpow_add_one hr.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (pow_pos hp 3).le h (by norm_num : (0:ℝ) ≤ 7/5 + 1)) (by positivity))
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast_mul hp.le,
      ← Real.rpow_natCast_mul hp.le,← Real.rpow_add hp,← Real.rpow_add hp,
      show X^2 = X^((2:ℝ)) by norm_num,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

def sample (j : ℕ) := 3^j * 2

theorem sample_scale (j : ℕ) : scale (sample j) = R j ^ 2 := by
  rw [sample,R,scale,scale,pow_mul]

theorem smaller_observation :
    Tendsto (fun j => Power.U (1/4) (scale (sample j)) datum /
      (scale (sample j))^((5:ℝ)/4)) atTop (𝓝 0) := by
  let E := ∑' k, radius k ^ ((7:ℝ)/5) * ‖datum k‖^2
  have hs := regular (by norm_num : (7:ℝ)/5 < 3/2)
  have hz : Tendsto (fun j => R j ^ (-(1:ℝ)/10) * E) atTop (𝓝 0) := by
    simpa only [neg_div,zero_mul,Function.comp_apply] using ((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 1/10)).comp R_limit).mul_const E
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz ?_ ?_
  · intro j
    have hp := zero_lt_one.trans_le (scale_ge (sample j))
    dsimp only
    exact div_nonneg (mul_nonneg hp.le (tsum_nonneg fun k =>
      mul_nonneg (Power.Sum.vpos _ hp k) (sq_nonneg _))) (by positivity)
  intro j
  have hp := R_pos j
  have hM : 1 ≤ R j ^ 2 := one_le_pow₀ (R_ge j)
  dsimp only
  rw [sample_scale,div_le_iff₀' (by positivity),← mul_assoc]
  refine hasSum_le ?_ (((Power.Sum.zSum (by norm_num : (1:ℝ)/4 ≤ 1) hM square_sum).mul_left
    (R j ^ 2))) (hs.hasSum.mul_left _)
  intro k
  rw [← mul_assoc,← mul_assoc]
  by_cases hk : k ∈ modes
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases gap j k hk with h|h
    · obtain ⟨i,hi⟩ := radius_mem hk
      exact low_weight (R_ge j) k (hi.symm ▸ R_pos i) h
    · exact high_weight (R_ge j) k h
  simp [datum,hk]

/-- This field cannot be the terminal trace of any finite maximal solution. -/
theorem not_trace {ν T : ℝ} {a : Field} {f : History} (hf : FiniteMaximal target ν a f T)
    (hn : 0 < ν) (ht : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (datum k))) : False := by
  let σ : Ioc (0:ℝ) target := ⟨1/4, by constructor <;> norm_num [target]⟩
  have he := Wide.at_trace hf (by norm_num [target]) (by norm_num [target]) hn σ ht
  rw [show 2*target-σ.val = 5/4 by norm_num [target,σ]] at he
  have hs : Tendsto sample atTop atTop := by
    refine tendsto_atTop_mono ?_ by_index.tendsto_atTop
    intro j
    unfold sample
    omega
  obtain ⟨j,hj,hj'⟩ := ((hs.eventually he).and
    (smaller_observation.eventually (gt_mem_nhds (amplitude_pos σ hn)))).exists
  exact hj'.not_ge ((le_div_iff₀ (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (scale_ge (sample j))) (5/4))).mpr hj)

end DSQG.Cascade.Wide.Example
