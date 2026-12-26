/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumTruncated

/-! # Arbitrary divergent decreasing weights and independent observation limits -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale)
open Floor.Weighted (band stride_five truncated)

variable {β A M : ℝ} {b : ℕ → ℝ} {a : Field}

private theorem weight_witness (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b)
    (hdiv : ¬ Summable b) (i : ℕ) (K : ℝ) :
    ∃ n : ℕ, K < ∑ j ∈ Finset.Ico i (i+n), b (5*j) := by
  by_contra! h
  apply stride_five h0 hm hdiv
  apply (summable_nat_add_iff i).mp
  refine summable_of_sum_range_le (c := K) (fun j => h0 _) (fun n => ?_)
  have ht := h n
  rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at ht
  simpa only [Nat.add_comm i] using ht

/-- It is enough to obtain the lower bound eventually in time for every
fixed sufficiently large dyadic scale. No coupling between the observation
cutoff and time is used. -/
theorem truncated_divergence {ι : Type*} {l : Filter ι} {f : ι → Field}
    (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b)
    (ha : ∀ᶠ t in l, Summable (fun k => ‖f t k‖^2) ∧ mass (f t) ≤ M)
    (hf : ∀ᶠ j : ℕ in atTop, ∀ᶠ t in l, A * (scale j)^β ≤ U β (scale j) (f t)) :
    Tendsto (fun p : ι × ℕ => truncated β b p.2 (f p.1))
      (l ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨i,hi⟩ := lower_truncated hb hu hA M
  obtain ⟨i',hi'⟩ := eventually_atTop.1 hf
  let m := max i i'
  refine tendsto_atTop.2 (fun K => ?_)
  obtain ⟨n, hw⟩ := weight_witness h0 hm hdiv m (sumFactor β * K / (A/2))
  let s := Finset.Ico m (m+n)
  have hs (j : ℕ) (hj : j ∈ s) := Finset.mem_Ico.mp hj
  have ht : ∀ᶠ t in l, ∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) (f t) := by
    rw [eventually_all_finset]
    exact fun j hj => hi' j ((le_max_right _ _).trans (hs j hj).1)
  have hJ : ∀ᶠ J : ℕ in atTop, ∀ j ∈ s, 5*j ≤ J := by
    rw [eventually_all_finset]
    exact fun j _ => eventually_ge_atTop _
  filter_upwards [((ha.and ht).prod_mk hJ)] with p hp
  have hl := hi h0 hm hp.1.1.1 hp.1.1.2 s
    (fun j hj => (le_max_left _ _).trans (hs j hj).1) hp.2 hp.1.2
  exact le_of_lt (lt_of_mul_lt_mul_left (((div_lt_iff₀' (half_pos hA)).mp hw).trans_le hl)
    (sumFactor_pos hb).le)

/-- A single square-summable field with a dyadic floor, for example a weak
terminal trace, cannot have a summable weighted critical energy. -/
theorem obstruction_monotone (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b)
    (ha : Summable (fun k => ‖a k‖^2)) (i : ℕ)
    (hf : ∀ j, i ≤ j → A * (scale j)^β ≤ U β (scale j) a) :
    ¬ Summable (fun k => b (band k) * radius k ^ (4-2*β) * ‖a k‖^2) := by
  intro hw
  let C := ∑' k, b (band k) * radius k ^ (4-2*β) * ‖a k‖^2
  have h := truncated_divergence (l := (atTop : Filter ℕ)) (f := fun _ => a)
    (M := mass a) hb hu hA h0 hm hdiv (Eventually.of_forall (fun _ => ⟨ha,le_rfl⟩))
    (eventually_atTop.2 ⟨i,fun j hj => Eventually.of_forall (fun _ => hf j hj)⟩)
  obtain ⟨p,hp⟩ := (h.eventually (eventually_gt_atTop C)).exists
  refine hp.not_ge (hasSum_le ?_ (Sum.truncSeries hu h0 hm ha p.2) hw.hasSum)
  intro k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (radius_nonneg k) _)
  split <;> [exact le_rfl; apply h0]

end DSQG.Power
