/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumKernel
public import Sqg.Floor.Logarithm

/-! # Explicit counts for the critical and logarithmically weaker energies -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Endpoint (scale scale_ge)

variable {β A : ℝ} {a : Field}

namespace Sum

theorem criticalSeries (hb : 0 < β) (hu : β ≤ 1) (ha : Rapid a) :
    Summable (fun k => radius k ^ (4 - 2*β) * ‖a k‖^2) := by
  apply ha.energy_series (m := 4) (w := fun k => radius k ^ (4 - 2*β))
  intro k
  have hr := radius_nonneg k
  rw [abs_of_nonneg (Real.rpow_nonneg hr _)]
  calc
    _ ≤ (1 + radius k)^(4 - 2*β) :=
      Real.rpow_le_rpow hr (le_add_of_nonneg_left zero_le_one) (by linarith)
    _ ≤ (1 + radius k)^((4:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hr) (by norm_num; linarith)
    _ = _ := Real.rpow_natCast _ _

theorem weightedSeries (hb : 0 < β) (hu : β ≤ 1) (ha : Rapid a) :
    Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (criticalSeries hb hu ha)
  · intro k
    have hl := Real.log_nonneg (le_add_of_nonneg_right (radius_nonneg k))
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (radius_nonneg k) _) (by positivity))
      (sq_nonneg _)
  intro k
  exact mul_le_mul_of_nonneg_right (div_le_self (Real.rpow_nonneg (radius_nonneg k) _)
    (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (radius_nonneg k)))))
    (sq_nonneg _)

/-- The weight applied at a cutoff may depend on its index. -/
theorem estimate (hb : 0 < β) (hu : β ≤ 1) (ha : Summable (fun k => ‖a k‖^2))
    {p : ℕ → ℝ} {d : Mode → ℝ} (h0 : ∀ j, 0 ≤ p j) (hd : ∀ k, 0 ≤ d k)
    (hpd : ∀ j k, scale j / max (radius k) (scale j) * p j ≤ d k)
    (hw : Summable (fun k => d k * radius k ^ (4-2*β) * ‖a k‖^2))
    (s : Finset ℕ) (hf : ∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) :
    A * ∑ j ∈ s, p j ≤ sumFactor β * energy (fun k => d k * radius k ^ (4-2*β)) a := by
  have hs : HasSum (fun k => ∑ j ∈ s, scale j * (v β (scale j) k * ‖a k‖^2) /
      (scale j)^β * p j) (∑ j ∈ s, U β (scale j) a / (scale j)^β * p j) := by
    refine hasSum_sum (f := fun j k => scale j * (v β (scale j) k * ‖a k‖^2) /
      (scale j)^β * p j) ?_
    intro j _
    exact (((zSum hu (scale_ge j) ha).mul_left _).div_const _).mul_right _
  refine le_trans ?_ (hasSum_le ?_ hs (hw.hasSum.mul_left (sumFactor β)))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (h0 j)
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (positive j) β)).mpr (hf j hj)
  intro k
  calc
    _ ≤ ∑ j ∈ s, d k * (w β (scale j) k / (scale j)^β * ‖a k‖^2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hpd j k)
        (mul_nonneg (div_nonneg (wpos β (positive j) k)
          (Real.rpow_nonneg (positive j).le _)) (sq_nonneg _)))
      exact le_of_eq (by unfold v; ring)
    _ ≤ d k * (sumFactor β * radius k ^ (4-2*β) * ‖a k‖^2) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (scalar hb hu k s) (sq_nonneg _)) (hd _)
    _ = _ := by ring

end Sum

/-- The complete critical Sobolev energy pays for each active cutoff. -/
theorem count (hb : 0 < β) (hu : β ≤ 1) (ha : Rapid a) (s : Finset ℕ)
    (hf : ∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) :
    A * (s.card : ℝ) ≤ sumFactor β * Cascade.critical β a := by
  have hpd (j : ℕ) (k : Mode) : scale j / max (radius k) (scale j) * 1 ≤ 1 := by
    rw [mul_one]
    exact div_le_one_of_le₀ (le_max_right _ _)
      ((Sum.positive j).le.trans (le_max_right _ _))
  have h := Sum.estimate hb hu (Rayleigh.mass_sum ha).summable
    (p := fun _ => 1) (d := fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
    hpd (by simpa using Sum.criticalSeries hb hu ha) s hf
  simpa [Cascade.critical] using h

/-- A harmonic sum can be charged to the energy with one logarithm removed.
The square-summable field may be a weak terminal trace. -/
theorem log_count (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (ha : Summable (fun k => ‖a k‖^2))
    (hw : Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2))
    (i n : ℕ) (hf : ∀ j ∈ Finset.Ico i (i+n), A * (scale j)^β ≤ U β (scale j) a) :
    A * (Real.log (((i+n : ℕ):ℝ)+1) - Real.log ((i:ℝ)+1)) ≤
      2 * sumFactor β * Floor.weightedCritical β a := by
  let d := fun k => 2 / (1 + Real.log (1 + radius k))
  have hd (k : Mode) : 0 ≤ d k := by
    have hl := Real.log_nonneg (le_add_of_nonneg_right (radius_nonneg k))
    unfold d
    positivity
  have hpd (j : ℕ) (k : Mode) :
      scale j / max (radius k) (scale j) * (1 / ((j:ℝ)+1)) ≤ d k := by
    rw [← mul_div_assoc, mul_one]
    exact Floor.Weighted.scale_log j (radius_nonneg k)
  have hd' : HasSum (fun k => d k * radius k ^ (4-2*β) * ‖a k‖^2)
      (2 * Floor.weightedCritical β a) := by
    refine (hw.hasSum.mul_left 2).congr_fun fun k => ?_
    unfold d
    ring
  refine (mul_le_mul_of_nonneg_left (Floor.log_harmonic i n) hA.le).trans ?_
  refine (Sum.estimate hb hu ha (p := fun j => 1 / ((j:ℝ)+1)) (fun _ => by positivity)
    hd hpd hd'.summable _ hf).trans_eq ?_
  rw [energy, hd'.tsum_eq]
  ring

/-- A single limiting trace obeying the persistent lower bound fails
the logarithmically weakened summability condition. -/
theorem obstruction_log (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (ha : Summable (fun k => ‖a k‖^2)) (i : ℕ)
    (hf : ∀ j ≥ i, A * (scale j)^β ≤ U β (scale j) a) :
    ¬ Summable (fun k => radius k ^ (4-2*β) / (1 + Real.log (1 + radius k)) * ‖a k‖^2) := by
  intro hw
  let C := 2 * sumFactor β * Floor.weightedCritical β a
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (C / A + Real.log ((i:ℝ)+1)))
  refine not_lt.mpr (log_count hb hu hA ha hw i n
    (fun j hj => hf j (Finset.mem_Ico.mp hj).1)) ?_
  apply (div_lt_iff₀' hA).mp
  rw [lt_sub_iff_add_lt,← Real.exp_lt_exp,Real.exp_log (by positivity),Nat.cast_add]
  exact hn.trans (by linarith only [Nat.cast_nonneg (α := ℝ) i])

end DSQG.Power
