/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Defs

/-!
# Symmetrization and the smallest member of a closed triad

All rearrangements are bijections of the full product lattice. Each
output has two orders of the inputs, and the three cyclic rotations
supply all possible outputs. Zero modes and ties have zero block.
Therefore one rotation carries the entire block whenever it is nonzero.
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

private lemma third_swap (p q : Mode) : third q p = third p q := by
  rw [third, third, add_comm q p]

private lemma third_cycle (p q : Mode) : third q (third p q) = p := by
  ext <;> simp [third]

private lemma third_back (p q : Mode) : third (third p q) p = q := by
  ext <;> simp [third]

private def output : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1 + v.2, v.1)
  invFun v := (v.2, v.1 - v.2)
  left_inv := by rintro ⟨p,q⟩; simp
  right_inv := by rintro ⟨k,p⟩; simp

private def cycle : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.2, third v.1 v.2)
  invFun v := (third v.1 v.2, v.1)
  left_inv := by rintro ⟨p,q⟩; simp only [third_cycle]
  right_inv := by rintro ⟨p,q⟩; simp only [third_back]

private lemma cycle_sum {g : Mode → Mode → ℝ} {s : ℝ}
    (h : HasSum (fun v : Mode × Mode => g v.1 v.2) s) :
    HasSum (fun v : Mode × Mode => g v.1 v.2 + g v.2 (third v.1 v.2) +
      g (third v.1 v.2) v.1) (s + s + s) :=
  (h.add (cycle.hasSum_iff.mpr h)).add (cycle.symm.hasSum_iff.mpr h)

private lemma raw_sum {a : Field} (ha : Datum a) :
    HasSum (fun v : Mode × Mode => raw a v.1 v.2) (work a) := by
  have hw (k : Mode) : |weight 3 k ^ 2| = weight 6 k := by
    rw [abs_of_nonneg (sq_nonneg _), weight, weight, ← pow_mul]
  have hs : Summable (fun k => |weight 3 k ^ 2| * ‖a k‖) := by
    simpa only [hw] using ha.2.summable_weight 6
  have ht := summable_weighted_triad (w := fun k => weight 3 k ^ 2) (c := a) ha.2 ha.2 hs
  have he : (∑' v : Mode × Mode, weight 3 v.1 ^ 2 *
      pair (a v.1) (interaction a a v.1 v.2)) = work a := by
    rw [ht.tsum_prod]
    simp only [work, pair_adv_tsum ha.2 ha.2, ← tsum_mul_left]
  have h := ht.hasSum
  rw [he] at h
  apply (output.hasSum_iff.mpr h).congr_fun
  rintro ⟨p,q⟩
  change raw a p q = weight 3 (p+q) ^ 2 * pair (a (p+q)) (interaction a a (p+q) p)
  have hew : W (radius (third p q)) = weight 3 (p+q)^2 := by
    rw [W, third, radius_neg, weight, ← pow_mul]
  rw [raw, hew, phase, third, ha.1.2, pair, interaction, add_sub_cancel_left]
  rw [show star (a (p+q)) * ((coupling p q : ℂ) * a p * a q) =
    (coupling p q : ℂ) * (a p * a q * star (a (p+q))) by ring]
  simp [coupling, mul_assoc]

private lemma phase_swap (a : Field) (p q : Mode) :
    phase a q p = phase a p q := by
  rw [phase, third_swap p q, mul_comm (a q) (a p), phase]

private lemma phase_cycle (a : Field) (p q : Mode) :
    phase a q (third p q) = phase a p q := by
  rw [phase, phase, third_cycle,
    show a q * a (third p q) * a p = a p * a q * a (third p q) by ring]

private lemma phase_back (a : Field) (p q : Mode) :
    phase a (third p q) p = phase a p q := by
  rw [phase, phase, third_back,
    show a (third p q) * a p * a q = a p * a q * a (third p q) by ring]

private lemma wedge_swap (p q : Mode) : wedge q p = -wedge p q := by unfold wedge; ring

private lemma wedge_cycle (p q : Mode) : wedge q (third p q) = wedge p q := by
  simp [wedge, third]
  ring

private lemma wedge_back (p q : Mode) : wedge (third p q) p = wedge p q := by
  simp [wedge, third]
  ring

private lemma two_inputs (a : Field) (p q : Mode) :
    raw a p q + raw a q p = W (radius (third p q)) *
      ((radius p)⁻¹ - (radius q)⁻¹) * (wedge p q * phase a p q) := by
  rw [raw, raw, third_swap p q, wedge_swap p q, phase_swap a p q, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma block_sum {a : Field} (ha : Datum a) :
    HasSum (fun v : Mode × Mode => block a v.1 v.2) (6 * work a) := by
  have hr := raw_sum ha
  have hp : HasSum (fun v : Mode × Mode => raw a v.1 v.2 + raw a v.2 v.1)
      (work a + work a) := hr.add ((Equiv.prodComm Mode Mode).hasSum_iff.mpr hr)
  have hc := cycle_sum (g := fun p q => raw a p q + raw a q p) hp
  rw [show 6 * work a = work a + work a + (work a + work a) + (work a + work a) by ring]
  apply hc.congr_fun
  rintro ⟨p,q⟩
  simp only [two_inputs, third_cycle, third_back, wedge_cycle, wedge_back,
    phase_cycle, phase_back, block, determinant, add_mul]

private lemma block_swap (a : Field) (p q : Mode) :
    block a q p = block a p q := by
  rw [block, block, third_swap p q, wedge_swap p q, phase_swap a p q, determinant, determinant]
  ring

private lemma block_cycle (a : Field) (p q : Mode) :
    block a q (third p q) = block a p q := by
  rw [block, block, third_cycle, wedge_cycle, phase_cycle, determinant, determinant]
  ring

private lemma block_back (a : Field) (p q : Mode) :
    block a (third p q) p = block a p q := by
  rw [block_swap a p (third p q), ← third_swap p q, block_cycle, block_swap a p q]

private lemma distinct {a : Field} {p q : Mode} (h : block a p q ≠ 0) :
    0 < radius p ∧ radius p ≠ radius q := by
  have hp : p ≠ 0 := by
    intro hp
    exact h (by simp [hp, block, wedge])
  refine ⟨zero_lt_one.trans_le (one_le_radius hp), ?_⟩
  intro he
  apply h
  rw [block, determinant, he]
  ring

private lemma split_cycle (a : Field) (p q : Mode) :
    block a p q = split a p q + split a q (third p q) + split a (third p q) p := by
  simp only [split, block_cycle, block_back, first, third_cycle, third_back]
  by_cases hb : block a p q = 0
  · simp [hb]
  obtain ⟨hp, hpq⟩ := distinct hb
  obtain ⟨hq, hqr⟩ := distinct (ne_of_eq_of_ne (block_cycle a p q) hb)
  obtain ⟨hr, hrp⟩ := distinct (ne_of_eq_of_ne (block_back a p q) hb)
  rcases lt_or_gt_of_ne hpq with h | h
  · rcases lt_or_gt_of_ne hrp with g | g
    · simp [hp, hq, hr, h, h.not_gt, g, g.not_gt, g.trans h]
    · simp [hp, hq, hr, h, h.not_gt, g, g.not_gt]
  · rcases lt_or_gt_of_ne hqr with g | g
    · simp [hp, hq, hr, h, h.not_gt, g, g.not_gt]
    · simp [hp, hq, hr, h, h.not_gt, g, g.not_gt, g.trans h]

/-- Each closed triad contributes at the unique smallest positive input.
The two orders of the larger modes account for the factor two. -/
theorem work_split {a : Field} (ha : Datum a) :
    HasSum (fun v : Mode × Mode => split a v.1 v.2) (2 * work a) := by
  have hb := block_sum ha
  have hs : Summable (fun v : Mode × Mode => split a v.1 v.2) := by
    apply Summable.of_norm_bounded hb.summable.abs
    rintro ⟨p,q⟩
    change ‖split a p q‖ ≤ |block a p q|
    rw [Real.norm_eq_abs, split]
    split
    · exact le_rfl
    · exact abs_zero.le.trans (abs_nonneg _)
  have hc := cycle_sum (g := split a) hs.hasSum
  have he := (hc.congr_fun (fun v : Mode × Mode => split_cycle a v.1 v.2)).unique hb
  have ht : (∑' v : Mode × Mode, split a v.1 v.2) = 2 * work a := by linarith only [he]
  rw [← ht]
  exact hs.hasSum

end DSQG.Directed
