/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideFloor

/-!
# A lacunary field distinguishing the observation powers

This is a test of the terminal inequalities. It is not asserted to be a
terminal trace of a solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide.Example

open Set Filter
open Endpoint (scale scale_ge)
open scoped Topology

def R (j : ℕ) := scale (3^j)

def mode (j : ℕ) : Mode := ((2:ℤ)^(3^j : ℕ),0)

def modes := {k : Mode | k ∈ range mode ∨ -k ∈ range mode}

open scoped Classical in
def datum : Field := fun k => if k ∈ modes then ((radius k ^ (-(3:ℝ)/4) : ℝ) : ℂ) else 0

theorem R_ge (j : ℕ) : 1 ≤ R j := scale_ge _

theorem R_pos (j : ℕ) : 0 < R j := zero_lt_one.trans_le (R_ge j)

theorem R_succ (j : ℕ) : R (j+1) = R j ^ 3 := by
  rw [R,R,scale,scale,pow_succ (3:ℕ),pow_mul]

theorem by_index : StrictMono (fun j : ℕ => (3:ℕ)^j) :=
  pow_right_strictMono₀ (by norm_num)

theorem R_strict : StrictMono R :=
  (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).comp by_index

theorem R_limit : Tendsto R atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp by_index.tendsto_atTop

theorem radius_mode (j : ℕ) : radius (mode j) = R j := by
  simp [mode,radius,R,scale,Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2^(3^j:ℕ))]

theorem mode_inj : Function.Injective mode := by
  intro i j h
  apply R_strict.injective
  rw [← radius_mode,← radius_mode,h]

theorem radius_mem {k : Mode} (hk : k ∈ modes) : ∃ j, radius k = R j := by
  rcases hk with ⟨j,rfl⟩ | ⟨j,h⟩
  · exact ⟨j,radius_mode j⟩
  exact ⟨j,by rw [← radius_neg k,← h,radius_mode]⟩

theorem mem_mode (j : ℕ) : mode j ∈ modes := Or.inl ⟨j,rfl⟩

theorem real_data : RealMeanZero datum := by
  constructor
  · have h : (0:Mode) ∉ modes := by
      intro hm
      obtain ⟨j,hj⟩ := radius_mem hm
      exact (R_pos j).ne' (hj.symm.trans radius_zero)
    simp [datum,h]
  intro k
  have h : -k ∈ modes ↔ k ∈ modes := by simp [modes,or_comm]
  by_cases hk : k ∈ modes <;> simp [datum,h,hk]

theorem square {k : Mode} (hk : k ∈ modes) : ‖datum k‖^2 = radius k ^ (-(3:ℝ)/2) := by
  obtain ⟨j,hj⟩ := radius_mem hk
  have hp := R_pos j
  simp only [datum,ite_eq_left hk,Complex.norm_real,Real.norm_eq_abs,hj,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  rw [pow_two,← Real.rpow_add hp,show -(3:ℝ)/4 + -3/4 = -3/2 by ring]

theorem regular {p : ℝ} (hp : p < 3/2) :
    Summable (fun k => radius k ^ p * ‖datum k‖^2) := by
  classical
  let V : Mode → ℝ := fun k => if k ∈ range mode then radius k ^ (p-3/2) else 0
  have hV (k : Mode) : 0 ≤ V k := by
    unfold V
    split
    · exact Real.rpow_nonneg (radius_nonneg _) _
    · exact le_rfl
  have hs : Summable V := by
    apply (mode_inj.summable_iff (f:=V) (fun k hk => by simp only [V,ite_eq_right hk])).mp
    have hg := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hp))
    refine (hg.comp_injective by_index.injective).congr ?_
    intro j
    have hm : mode j ∈ range mode := ⟨j,rfl⟩
    simp only [Function.comp_apply,V,ite_eq_left hm,radius_mode,R,scale]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hneg : Summable (V ∘ (Equiv.neg Mode)) := ((Equiv.neg Mode).summable_iff).mpr hs
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg (radius_nonneg _) _) (sq_nonneg _)) ?_ (hs.add hneg)
  intro k
  change radius k ^ p * ‖datum k‖^2 ≤ V k + V (-k)
  by_cases hk : k ∈ modes
  · obtain ⟨j,hj⟩ := radius_mem hk
    have hr : 0 < radius k := hj.symm ▸ R_pos j
    rw [square hk,← Real.rpow_add hr,show p + -3/2 = p-3/2 by ring]
    rcases hk with h|h
    · exact (show radius k ^ (p-3/2) ≤ V k by simp only [V,ite_eq_left h,le_refl]).trans (le_add_of_nonneg_right (hV _))
    · exact (show radius k ^ (p-3/2) ≤ V (-k) by simp only [V,ite_eq_left h,radius_neg,le_refl]).trans (le_add_of_nonneg_left (hV _))
  simpa [datum,hk] using add_nonneg (hV k) (hV (-k))

theorem square_sum : Summable (fun k => ‖datum k‖^2) := by
  simpa using regular (by norm_num : (0:ℝ) < 3/2)

theorem gap (j : ℕ) (k : Mode) (hk : k ∈ modes) : radius k ≤ R j ∨ R j ^ 3 ≤ radius k := by
  obtain ⟨i,hi⟩ := radius_mem hk
  rw [hi,← R_succ]
  exact (le_or_gt i j).imp (fun h => R_strict.monotone h)
    (fun h => R_strict.monotone (Nat.succ_le_of_lt h))

end DSQG.Cascade.Wide.Example
