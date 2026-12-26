/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
import Mathlib.Tactic.Abel

/-!
# Full permutation symmetry of the periodic SQG flux

The ordered pair (k,p) represents the triple (k,p,-k-p). No triple is
removed, even at repeated or zero frequencies. The six permutations are
summed with multiplicity, so the identity also holds on the diagonals.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.FluxData

def third (k p : Mode) : Mode := -k - p

lemma closed (k p : Mode) : k + p + third k p = 0 := by unfold third; abel

private lemma third_flip (k p : Mode) : third k (third k p) = p := by unfold third; abel
private lemma third_cyc (k p : Mode) : third p (third k p) = k := by unfold third; abel
private lemma third_back (k p : Mode) : third (third k p) k = p := by unfold third; abel

private def flip : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1, third v.1 v.2)
  invFun v := (v.1, third v.1 v.2)
  left_inv := by rintro ⟨k,p⟩; simp only [third_flip]
  right_inv := by rintro ⟨k,p⟩; simp only [third_flip]

private def rotate : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.2, third v.1 v.2)
  invFun v := (third v.1 v.2, v.1)
  left_inv := by rintro ⟨k,p⟩; simp only [third_cyc]
  right_inv := by rintro ⟨k,p⟩; simp only [third_back]

private def unpack (f : Mode → Mode → Mode → ℝ) (v : Mode × Mode) : ℝ :=
  f v.1 v.2 (third v.1 v.2)

private def orbit (f : Mode → Mode → Mode → ℝ) (k p q : Mode) : ℝ :=
  (f k p q + f k q p) + (f p q k + f p k q) + (f q k p + f q p k)

private lemma six {f : Mode → Mode → Mode → ℝ} {L : ℝ}
    (h : HasSum (unpack f) L) : HasSum (unpack (orbit f)) (6 * L) := by
  have h₂ : HasSum (fun v : Mode × Mode =>
      f v.1 v.2 (third v.1 v.2) + f v.1 (third v.1 v.2) v.2) (L + L) := by
    apply (h.add (flip.hasSum_iff.mpr h)).congr_fun
    rintro ⟨k,p⟩
    simp only [unpack, Function.comp_apply, flip, Equiv.coe_fn_mk, third_flip]
  rw [show 6 * L = (L + L) + (L + L) + (L + L) by ring]
  apply ((h₂.add (rotate.hasSum_iff.mpr h₂)).add (rotate.symm.hasSum_iff.mpr h₂)).congr_fun
  rintro ⟨k,p⟩
  simp only [unpack, orbit, Function.comp_apply, rotate, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    third_cyc, third_back]

private def negOutput : Mode × Mode ≃ Mode × Mode where
  toFun v := (-v.1, v.2)
  invFun v := (-v.1, v.2)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨k,p⟩; simp

private def ordered (W : Mode → ℝ) (a : Field) (k p q : Mode) : ℝ :=
  W k * coupling p q * (a k * a p * a q).re

private lemma ordered_sum {a : Field} (ha : Datum a) {W : Mode → ℝ}
    (he : ∀ k, W (-k) = W k) (hs : Summable (fun k => |W k| * ‖a k‖)) :
    HasSum (unpack (ordered W a)) (F W a) := by
  have ht := summable_weighted_triad (w := W) (c := a) ha.2 ha.2 hs
  have hx : (∑' v : Mode × Mode, W v.1 * pair (a v.1) (interaction a a v.1 v.2)) =
      F W a := by
    rw [ht.tsum_prod]
    simp only [F, pair_adv_tsum ha.2 ha.2, ← tsum_mul_left]
  have h := ht.hasSum
  rw [hx] at h
  apply (negOutput.hasSum_iff.mpr h).congr_fun
  rintro ⟨k,p⟩
  change W k * coupling p (-k-p) * (a k * a p * a (-k-p)).re =
    W (-k) * pair (a (-k)) (interaction a a (-k) p)
  rw [he k, ha.1.2 k, pair, star_star, interaction]
  rw [show a k * ((coupling p (-k-p) : ℂ) * a p * a (-k-p)) =
      (coupling p (-k-p) : ℂ) * (a k * a p * a (-k-p)) by ring]
  simp [mul_assoc]

private lemma both_inputs (W : Mode → ℝ) (a : Field) (k p q : Mode) :
    ordered W a k p q + ordered W a k q p =
      W k * wedge p q * ((radius p)⁻¹ - (radius q)⁻¹) * (a k * a p * a q).re := by
  have hw : wedge q p = -wedge p q := by unfold wedge; ring
  rw [ordered, ordered, coupling, coupling, hw, mul_right_comm (a k) (a q) (a p)]
  simp only [div_eq_mul_inv]
  ring

/-- An even real weight gives the fully symmetric interaction after inserting
the reality condition on the scalar. -/
lemma symmetrize {a : Field} (ha : Datum a) {W : Mode → ℝ}
    (he : ∀ k, W (-k) = W k) (hs : Summable (fun k => |W k| * ‖a k‖)) :
    HasSum (fun v : Mode × Mode =>
      wedge v.2 (third v.1 v.2) *
        (W v.1 * ((radius v.2)⁻¹ - (radius (third v.1 v.2))⁻¹) +
         W v.2 * ((radius (third v.1 v.2))⁻¹ - (radius v.1)⁻¹) +
         W (third v.1 v.2) * ((radius v.1)⁻¹ - (radius v.2)⁻¹)) *
        (a v.1 * a v.2 * a (third v.1 v.2)).re) (6 * F W a) := by
  apply (six (ordered_sum ha he hs)).congr_fun
  rintro ⟨k,p⟩
  have h₁ : wedge (third k p) k = wedge p (third k p) := by simp [wedge,third]; ring
  have h₂ : wedge k p = wedge p (third k p) := by simp [wedge,third]; ring
  simp only [unpack, orbit, both_inputs, h₁, h₂]
  rw [show a p * a (third k p) * a k = a k * a p * a (third k p) by ring,
      show a (third k p) * a k * a p = a k * a p * a (third k p) by ring]
  ring

/-- Each of the six products in the pointwise bound has the same total. -/
lemma majorant_sum {f g : Mode → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) :
    HasSum (fun v : Mode × Mode =>
      f v.1 * (g v.2 + g (third v.1 v.2)) +
      f v.2 * (g (third v.1 v.2) + g v.1) +
      f (third v.1 v.2) * (g v.1 + g v.2))
        (6 * ((∑' k, f k) * (∑' k, g k))) := by
  have hp := hf.hasSum.mul hg.hasSum (hf.mul_of_nonneg hg hf₀ hg₀)
  apply (six (f := fun k p _ => f k * g p) hp).congr_fun
  intro v
  simp only [unpack, orbit, mul_add]

end DSQG.Cascade.FluxData
