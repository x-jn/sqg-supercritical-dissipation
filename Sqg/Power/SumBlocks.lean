/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumGeometric
public import Sqg.Power.SumTruncated

/-! # Locating a contributing dyadic shell for a given cutoff -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Endpoint (scale)
open Floor.Weighted (band band_spec)

/-- Squared critical energy on 2^i ≤ |k| < 2^(i+1). The zero mode,
assigned to block zero, has zero weight for every exponent in range. -/
def block (β : ℝ) (i : ℕ) (a : Field) : ℝ :=
  energy (fun k => if band k = i then radius k ^ (4-2*β) else 0) a

namespace Sum

variable {β A M : ℝ} {a : Field}

theorem block_pos (β : ℝ) (i : ℕ) (a : Field) : 0 ≤ block β i a := by
  refine tsum_nonneg fun k => mul_nonneg ?_ (sq_nonneg _)
  dsimp only
  split <;> [exact Real.rpow_nonneg (radius_nonneg k) _; exact le_rfl]

theorem blockSum (hu : β ≤ 1) (ha : Summable (fun k => ‖a k‖^2)) (i : ℕ) :
    HasSum (fun k => (if band k = i then radius k ^ (4-2*β) else 0) * ‖a k‖^2)
      (block β i a) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_
    (ha.mul_left (scale (i+1) ^ (4-2*β))))
  · intro k
    refine mul_nonneg ?_ (sq_nonneg _)
    split <;> [exact Real.rpow_nonneg (radius_nonneg k) _; exact le_rfl]
  intro k
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split
  · rename_i hki
    have h : radius k ≤ scale (i+1) := by
      by_cases hk : k = 0
      · rw [hk,radius_zero]
        exact (positive _).le
      rw [← hki]
      exact (band_spec hk).2.le
    exact Real.rpow_le_rpow (radius_nonneg _) h (by linarith)
  · exact Real.rpow_nonneg (positive _).le _

private theorem element (hb : 0 < β) (hu : β ≤ 1) (j : ℕ) (k : Mode) :
    scale j * v β (scale j) k / (scale j)^β ≤
    (∑ i ∈ Finset.range (5*j), 2 * kernel β j i *
      (if band k = i then radius k ^ (4-2*β) else 0)) + 1 / (scale j)^β := by
  have hp := Real.rpow_pos_of_pos (positive j) β
  have hn (i : ℕ) : 0 ≤ 2 * kernel β j i *
      (if band k = i then radius k ^ (4-2*β) else 0) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (kernel_pos _ _ _).le) ?_
    split <;> [exact Real.rpow_nonneg (radius_nonneg k) _;exact le_rfl]
  by_cases hk : k = 0
  · refine (near β j k).trans ?_
    have hz : w β (scale j) k = 0 := by
      rw [hk,w,radius_zero,min_eq_left (positive _).le,
        Real.zero_rpow (by linarith : 4-β ≠ 0)]
    rw [hz,zero_div]
    exact add_nonneg (Finset.sum_nonneg (fun i _ => hn i)) (by positivity)
  rcases lt_or_ge (radius k) (scale (5*j)) with hr | hr
  · have hmem : band k ∈ Finset.range (5*j) := by
      apply Finset.mem_range.mpr
      by_contra! he
      have hle : scale (5*j) ≤ scale (band k) :=
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
      exact hr.not_ge (hle.trans (band_spec hk).1)
    refine (near β j k).trans ((shell_weight hb hu j hk).trans ?_)
    rw [kernel_comm β (band k) j]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hsingle := Finset.single_le_sum (fun i _ => hn i) hmem
    rw [ite_eq_left rfl] at hsingle
    exact hsingle
  · exact (far hb hu j hr).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hn i)))

theorem block_control (hb : 0 < β) (hu : β ≤ 1) (ha : Summable (fun k => ‖a k‖^2))
    (j : ℕ) :
    U β (scale j) a / (scale j)^β ≤
    (∑ i ∈ Finset.range (5*j), 2 * kernel β j i * block β i a) +
      1 / (scale j)^β * mass a := by
  have hm' : HasSum (fun k => ‖a k‖^2) (mass a) := by simpa [mass,energy] using ha.hasSum
  have hs : HasSum (fun k => ∑ i ∈ Finset.range (5*j), 2 * kernel β j i *
      ((if band k = i then radius k ^ (4-2*β) else 0) * ‖a k‖^2))
      (∑ i ∈ Finset.range (5*j), 2 * kernel β j i * block β i a) := by
    refine hasSum_sum (f := fun i k => 2 * kernel β j i *
      ((if band k = i then radius k ^ (4-2*β) else 0) * ‖a k‖^2)) ?_
    intro i _
    exact (blockSum hu ha i).mul_left _
  refine hasSum_le ?_ (((zSum hu (Endpoint.scale_ge j) ha).mul_left _).div_const _)
    (hs.add (hm'.mul_left _))
  intro k
  have h := mul_le_mul_of_nonneg_right (element hb hu j k) (sq_nonneg ‖a k‖)
  rw [add_mul,Finset.sum_mul,div_mul_eq_mul_div,mul_assoc] at h
  simpa only [mul_assoc] using h

def threshold (β A : ℝ) := A / (8 * cost (β/2))

theorem threshold_pos (hb : 0 < β) (hA : 0 < A) : 0 < threshold β A :=
  div_pos hA (mul_pos (by norm_num) (cost_pos (half_pos hb)))

/-- At least one shell contributes above an exponentially increasing
threshold as its index moves away from j. A single shell may serve more
than one j. -/
theorem witness (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (ha : Summable (fun k => ‖a k‖^2)) {j : ℕ}
    (hleak : 1 / (scale j)^β * mass a ≤ A/2)
    (hf : A * (scale j)^β ≤ U β (scale j) a) :
    ∃ i ∈ Finset.range (5*j), threshold β A ≤ kernel (β/2) j i * block β i a := by
  have hl := (le_div_iff₀ (Real.rpow_pos_of_pos (positive j) β)).mpr hf
  have h := hl.trans (block_control hb hu ha j)
  by_contra! hw
  have hs : ∑ i ∈ Finset.range (5*j), 2 * kernel β j i * block β i a ≤ A/4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (5*j), 2 * threshold β A * kernel (β/2) j i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [kernel_double β j i]
        exact (le_of_eq (by ring : 2 * (kernel (β/2) j i * kernel (β/2) j i) *
          block β i a = 2 * (kernel (β/2) j i * block β i a) * kernel (β/2) j i)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i hi).le (by norm_num))
            (kernel_pos _ _ _).le)
      _ ≤ 2 * threshold β A * cost (β/2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (kernel_sum (half_pos hb) _ _)
          (mul_nonneg (by norm_num) (threshold_pos hb hA).le)
      _ = A/4 := by
        have hcp := cost_pos (half_pos hb)
        unfold threshold
        field_simp
        ring
  linarith only [hs,h,hleak,hA]

end Sum
end DSQG.Power
