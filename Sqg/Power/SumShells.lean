/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumBesov

/-! # Independent limits for Besov shell observations -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale)

variable {β q A M : ℝ} {b : ℕ → ℝ} {a : Field}

private theorem big_shells (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b)
    (hdiv : ¬ Summable b) (i : ℕ) (K : ℝ) :
    ∃ s : Finset ℕ, (∀ j ∈ s, i ≤ j) ∧ K < ∑ j ∈ s, b (5*j) := by
  by_contra! h
  apply Floor.Weighted.stride_five h0 hm hdiv
  apply (summable_nat_add_iff i).mp
  refine summable_of_sum_range_le (c := K) (fun _ => h0 _) (fun n => ?_)
  have ht := h (Finset.Ico i (i+n)) (fun _ hj => (Finset.mem_Ico.mp hj).1)
  rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at ht
  simpa only [Nat.add_comm i] using ht

/-- Every positive finite Besov summation exponent allows arbitrary
nonnegative decreasing divergent weights. -/
theorem shell_divergence {ι : Type*} {l : Filter ι} {f : ι → Field}
    (hb : 0 < β) (hu : β ≤ 1) (hq : 0 < q) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b)
    (ha : ∀ᶠ t in l, Summable (fun k => ‖f t k‖^2) ∧ mass (f t) ≤ M)
    (hf : ∀ᶠ j : ℕ in atTop, ∀ᶠ t in l, A * (scale j)^β ≤ U β (scale j) (f t)) :
    Tendsto (fun p : ι × ℕ => shellSum β q b p.2 (f p.1))
      (l ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨i,hi⟩ := lower_besov hb hu hq hA M
  obtain ⟨i',hi'⟩ := eventually_atTop.1 hf
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨s,hs,hw⟩ := big_shells h0 hm hdiv (max i i') (K / shellFactor β q A)
  have ht : ∀ᶠ t in l, ∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) (f t) := by
    rw [eventually_all_finset]
    exact fun j hj => hi' j ((le_max_right _ _).trans (hs j hj))
  have hJ : ∀ᶠ J : ℕ in atTop, ∀ j ∈ s, 5*j ≤ J := by
    rw [eventually_all_finset]
    exact fun j _ => eventually_ge_atTop _
  filter_upwards [((ha.and ht).prod_mk hJ)] with p hp
  have hl := hi h0 hm hp.1.1.1 hp.1.1.2 s
    (fun j hj => (le_max_left _ _).trans (hs j hj)) hp.2 hp.1.2
  exact (((div_lt_iff₀' (shellFactor_pos hb hq hA)).mp hw).trans_le hl).le

theorem obstruction_besov (hb : 0 < β) (hu : β ≤ 1) (hq : 0 < q) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hdiv : ¬ Summable b)
    (ha : Summable (fun k => ‖a k‖^2))
    (hf : ∀ᶠ j : ℕ in atTop, A * (scale j)^β ≤ U β (scale j) a) :
    ¬ Summable (fun i => b i * (block β i a)^(q/2)) := by
  intro hw
  let C := ∑' i, b i * (block β i a)^(q/2)
  have h := shell_divergence (l := (atTop : Filter ℕ)) (f := fun _ => a)
    (M := mass a) hb hu hq hA h0 hm hdiv (Eventually.of_forall (fun _ => ⟨ha,le_rfl⟩))
    (hf.mono (fun _ h => Eventually.of_forall (fun _ => h)))
  obtain ⟨p,hp⟩ := (h.eventually (eventually_gt_atTop C)).exists
  exact hp.not_ge (hw.sum_le_tsum (Finset.range p.2) (fun _ _ =>
    mul_nonneg (h0 _) (Real.rpow_nonneg (Sum.block_pos _ _ _) _)))

private theorem shell_decay (hb : 0 < β) (hu : β ≤ 1) (ha : Rapid a) (i : ℕ) :
    scale i * block β i a ≤ energy (weight 5) a := by
  have hs := ha.energy_series (m := 5) (w := weight 5)
    (fun k => le_of_eq (abs_of_nonneg (weight_nonneg _ _)))
  refine hasSum_le ?_ ((Sum.blockSum hu (Rayleigh.mass_sum ha).summable i).mul_left _)
    hs.hasSum
  intro k
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split
  · rename_i hki
    by_cases hk : k = 0
    · rw [hk,radius_zero,Real.zero_rpow (by linarith : 4-2*β ≠ 0),mul_zero]
      exact weight_nonneg _ _
    have hr := radius_nonneg k
    have hle : scale i ≤ radius k := hki ▸ (Floor.Weighted.band_spec hk).1
    have hp : radius k ^ (4-2*β) ≤ radius k ^ 4 := by
      refine (Real.rpow_le_rpow_of_exponent_le (one_le_radius hk)
        (show 4-2*β ≤ 4 by linarith)).trans_eq ?_
      rw [Real.rpow_ofNat]
    calc
      _ ≤ radius k * radius k ^ 4 :=
        mul_le_mul hle hp (Real.rpow_nonneg hr _) hr
      _ = radius k ^ 5 := by ring
      _ ≤ _ := pow_le_pow_left₀ hr (le_add_of_nonneg_left zero_le_one) _
  · rw [mul_zero]
    exact weight_nonneg _ _

/-- Justify the use of an infinite sum at every regular time. -/
theorem shell_summable (hb : 0 < β) (hu : β ≤ 1) (hq : 0 < q) (ha : Rapid a) :
    Summable (fun i => (block β i a)^(q/2)) := by
  let E := energy (weight 5) a
  have hE : 0 ≤ E := tsum_nonneg fun _ => mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
  refine summable_of_sum_le (fun _ => Real.rpow_nonneg (Sum.block_pos _ _ _) _)
    (c := Sum.cost (q/2) * E^(q/2)) fun s => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sum.kernel_sum (half_pos hq) 0 s)
    (Real.rpow_nonneg hE _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Sum.kernel_eq (Nat.zero_le i), show scale 0 = 1 from pow_zero _, Real.one_rpow,
    one_div, ← Real.inv_rpow (Sum.positive _).le, ← Real.mul_rpow
      (inv_nonneg.mpr (Sum.positive i).le) hE]
  apply Real.rpow_le_rpow (Sum.block_pos _ _ _) _ (half_pos hq).le
  rw [le_inv_mul_iff₀ (Sum.positive i)]
  exact shell_decay hb hu ha i

end DSQG.Power
