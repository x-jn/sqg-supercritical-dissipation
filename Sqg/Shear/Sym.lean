/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Defs

/-!
# Symmetrization of the anisotropic transfer

The weight is even and bounded by the sixth-order isotropic weight.
Absolute convergence therefore permits each of the six permutations of
a closed triad. The interchange of two inputs reverses both the
coefficient and the wedge, and cyclic rotation preserves both.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

private lemma weight_even (h : ℝ) (k : Mode) : w h (-k) = w h k := by
  simp [w, gap, rho]

private lemma majorant {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/4) (k : Mode) :
    |w h k| ≤ weight 6 k := by
  have hg : |gap k| ≤ 1 := by
    rw [gap]
    split
    · rename_i hr
      rw [abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le))]
      exact sub_le_self _ (inv_nonneg.mpr (radius_nonneg k))
    · simp
  have hx : h * |(k.1 : ℝ)| ≤ radius k :=
    (mul_le_mul_of_nonneg_left (abs_fst_le_radius k) hh.le).trans
      (mul_le_of_le_one_left (radius_nonneg k) (by linarith only [hu]))
  have hp : 0 ≤ rho h k := zero_le_one.trans (le_max_left _ _)
  have hl : rho h k ≤ 1 + radius k :=
    max_le (le_add_of_nonneg_right (radius_nonneg k))
      ((max_le hx (abs_snd_le_radius k)).trans (le_add_of_nonneg_left zero_le_one))
  rw [w, abs_mul, abs_of_nonneg (pow_nonneg hp 6)]
  exact (mul_le_of_le_one_left (pow_nonneg hp 6) hg).trans (pow_le_pow_left₀ hp hl 6)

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

private def ordered (h : ℝ) (a : Field) (p q : Mode) : ℝ :=
  w h (third p q) * (wedge p q / radius p) * Directed.phase a p q

private lemma ordered_sum {h : ℝ} {a : Field} (ha : Datum a) (hh : 0 < h) (hu : h ≤ 1/4) :
    HasSum (fun v : Mode × Mode => ordered h a v.1 v.2) (transfer h a) := by
  have hs : Summable (fun k => |w h k| * ‖a k‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (majorant hh hu k) (norm_nonneg _))
      (ha.2.summable_weight 6)
  have ht := summable_weighted_triad (w := w h) (c := a) ha.2 ha.2 hs
  have he : (∑' v : Mode × Mode, w h v.1 *
      pair (a v.1) (interaction a a v.1 v.2)) = transfer h a := by
    rw [ht.tsum_prod]
    simp only [transfer, pair_adv_tsum ha.2 ha.2, ← tsum_mul_left]
  have hs' := ht.hasSum
  rw [he] at hs'
  apply (output.hasSum_iff.mpr hs').congr_fun
  rintro ⟨p,q⟩
  change ordered h a p q = w h (p+q) * pair (a (p+q)) (interaction a a (p+q) p)
  rw [ordered, Directed.phase, third, weight_even, ha.1.2, pair, interaction, add_sub_cancel_left]
  rw [show star (a (p+q)) * ((coupling p q : ℂ) * a p * a q) =
    (coupling p q : ℂ) * (a p * a q * star (a (p+q))) by ring]
  simp [coupling, mul_assoc]

private lemma phase_swap (a : Field) (p q : Mode) :
    Directed.phase a q p = Directed.phase a p q := by
  rw [Directed.phase, third_swap p q, mul_comm (a q) (a p), Directed.phase]

private lemma phase_cycle (a : Field) (p q : Mode) :
    Directed.phase a q (third p q) = Directed.phase a p q := by
  rw [Directed.phase, Directed.phase, third_cycle,
    show a q * a (third p q) * a p = a p * a q * a (third p q) by ring]

private lemma phase_back (a : Field) (p q : Mode) :
    Directed.phase a (third p q) p = Directed.phase a p q := by
  rw [Directed.phase, Directed.phase, third_back,
    show a (third p q) * a p * a q = a p * a q * a (third p q) by ring]

private lemma wedge_swap (p q : Mode) : wedge q p = -wedge p q := by unfold wedge; ring

private lemma wedge_cycle (p q : Mode) : wedge q (third p q) = wedge p q := by
  simp [wedge, third]
  ring

private lemma wedge_back (p q : Mode) : wedge (third p q) p = wedge p q := by
  simp [wedge, third]
  ring

private lemma two_inputs (h : ℝ) (a : Field) (p q : Mode) :
    ordered h a p q + ordered h a q p = w h (third p q) *
      ((radius p)⁻¹ - (radius q)⁻¹) * (wedge p q * Directed.phase a p q) := by
  rw [ordered, ordered, third_swap p q, wedge_swap p q, phase_swap a p q,
    div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem triad_sum {h : ℝ} {a : Field} (ha : Datum a) (hh : 0 < h) (hu : h ≤ 1/4) :
    HasSum (fun v : Mode × Mode => triad h a v.1 v.2) (6 * transfer h a) := by
  have hr := ordered_sum ha hh hu
  have hp : HasSum (fun v : Mode × Mode => ordered h a v.1 v.2 + ordered h a v.2 v.1)
      (transfer h a + transfer h a) := hr.add ((Equiv.prodComm Mode Mode).hasSum_iff.mpr hr)
  have hc := cycle_sum (g := fun p q => ordered h a p q + ordered h a q p) hp
  rw [show 6 * transfer h a = transfer h a + transfer h a +
    (transfer h a + transfer h a) + (transfer h a + transfer h a) by ring]
  apply hc.congr_fun
  rintro ⟨p,q⟩
  simp only [two_inputs, third_cycle, third_back, wedge_cycle, wedge_back,
    phase_cycle, phase_back, triad, coeff, add_mul]

theorem triad_cycle (h : ℝ) (a : Field) (p q : Mode) :
    triad h a q (third p q) = triad h a p q := by
  rw [triad, triad, third_cycle, wedge_cycle, phase_cycle, coeff, coeff]
  ring

theorem triad_swap (h : ℝ) (a : Field) (p q : Mode) :
    triad h a q p = triad h a p q := by
  rw [triad, triad, third_swap p q, wedge_swap p q, phase_swap a p q, coeff, coeff]
  ring

end DSQG.Shear
