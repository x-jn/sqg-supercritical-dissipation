/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Examples
import Mathlib.Tactic.Tauto

/-! # A global family supported initially on one triad and its reflection

The data are scalar multiples of the initial polynomial of Kiselev and Nazarov,
*A simple energy pump for the surface quasi-geostrophic equation*, §2 after (3),
arXiv:1106.4591v1. Their equation is inviscid.
-/

@[expose] public section
noncomputable section
namespace DSQG.DirectedExample

def p : Mode := (1, 0)
def q : Mode := (0, 2)
def r : Mode := -(p + q)

def modes : Finset Mode := {p, -p, q, -q, r, -r}

def a (m d : ℝ) : Field := fun k =>
  if k = p ∨ k = -p then (m : ℂ) else if k ∈ modes then (d : ℂ) else 0

private lemma vanishes {k : Mode} (hk : k ∉ modes) (m d : ℝ) : a m d k = 0 := by
  have hp : ¬ (k = p ∨ k = -p) := by
    rintro (rfl|rfl) <;> exact hk (by simp [modes])
  simp [a, hp, hk]

theorem datum (m d : ℝ) : Datum (a m d) := by
  refine ⟨⟨vanishes (by decide : (0:Mode) ∉ modes) m d, fun k => ?_⟩, fun _ => ?_⟩
  · have hpair : (-k = p ∨ -k = -p) ↔ (k = p ∨ k = -p) := by
      simp only [neg_eq_iff_eq_neg, neg_neg]
      tauto
    have hneg : -k ∈ modes ↔ k ∈ modes := by
      simp only [modes, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
      tauto
    simp only [a, hpair, hneg]
    split_ifs <;> simp
  · exact summable_of_ne_finset_zero (s := modes) (fun k hk => by simp [vanishes hk m d])

private lemma moment (w : Mode → ℝ) (m d : ℝ) :
    energy w (a m d) = ∑ k ∈ modes, w k * ‖a m d k‖^2 :=
  tsum_eq_sum (fun k hk => by simp [vanishes hk m d])

private lemma sum_bound {F : Mode → ℝ} {C : ℝ} (h : ∀ k ∈ modes, F k ≤ C) :
    ∑ k ∈ modes, F k ≤ 6 * C := by
  have hc : modes.card = 6 := by decide
  exact (Finset.sum_le_sum h).trans_eq (by simp [hc, nsmul_eq_mul])

private lemma norm_bound {m d : ℝ} (hd : d^2 ≤ m^2) (k : Mode) (hk : k ∈ modes) :
    ‖a m d k‖^2 ≤ m^2 := by
  rw [a, ite_eq_left hk]
  split <;> rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hd

private lemma mass_bound {m d : ℝ} (hd : d^2 ≤ m^2) : mass (a m d) ≤ 6 * m^2 := by
  rw [mass, moment]
  exact sum_bound (fun k hk => by simpa only [one_mul] using norm_bound hd k hk)

private lemma excess_bound (m d : ℝ) : excess (a m d) ≤ 6 * d^2 := by
  rw [excess, mass, ham, moment, moment, ← Finset.sum_sub_distrib]
  apply sum_bound
  intro k hk
  by_cases hp : k = p ∨ k = -p
  · have hrad : radius k = 1 := by
      rcases hp with rfl|rfl <;> norm_num [p, radius]
    simp [hrad, sq_nonneg]
  · rw [one_mul, a, ite_eq_right hp, ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))

private lemma sob_bound {m d : ℝ} (hd : d^2 ≤ m^2) :
    sob 5 (a m d) ≤ 6 * ((4^5)^2 * m^2) := by
  rw [sob, moment]
  apply sum_bound
  intro k hk
  have hr : radius k ≤ 3 := by
    simp only [modes, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply le_of_sq_le_sq _ (by norm_num) <;> norm_num [radius_sq, r, p, q]
  have hw : weight 5 k ≤ 4^5 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg k)) (by linarith) 5
  exact mul_le_mul (pow_le_pow_left₀ (weight_nonneg _ _) hw 2)
    (norm_bound hd k hk) (sq_nonneg _) (by norm_num)

/-- Every positive amplitude on the unit shell admits a positive common
amplitude on the remaining two shells, with an explicit global solution
criterion for the resulting six-mode datum. -/
theorem small_global {β ν m : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hm : 0 < m) :
    ∃ d : ℝ, 0 < d ∧ ∃ f, Global β ν (a m d) f := by
  let N := TwoWaves.scale β ν (2*m)
  have hN : 2 ≤ N := TwoWaves.scale_ge_two
  have hN1 : 1 ≤ N := by linarith
  have hNp : 0 < N := zero_lt_one.trans_le hN1
  let d := m / N^2
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : d^2 ≤ m^2 :=
    pow_le_pow_left₀ hd.le (div_le_self hm.le (one_le_pow₀ hN1)) 2
  have hd₄ : N^4 * d^2 = m^2 := by
    have he : d * N^2 = m := div_mul_cancel₀ _ (by positivity)
    calc
      _ = (d * N^2)^2 := by ring
      _ = _ := by rw [he]
  have hscale : 2^24 * (4*m) ≤ ν * N^β := by
    rw [show 4*m = 2*(2*m) by ring]
    exact TwoWaves.scale_bound hb hn (by positivity)
  have hi : InBasin β ν N (4*m) (a m d) := by
    refine ⟨hN1, by positivity, hscale, ?_, ?_, ?_⟩
    · linarith only [mass_bound hd₂, sq_nonneg m]
    · have he := mul_le_mul_of_nonneg_left (excess_bound m d) (show 0 ≤ N^4 by positivity)
      linarith only [he, hd₄, sq_nonneg m]
    · have ht := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hN 6) (sq_nonneg m)
      linarith only [sob_bound hd₂, ht, sq_pos_of_pos hm]
  obtain ⟨f, hf, -⟩ := global_of_basin hb hu hn (datum m d) hi
  exact ⟨d, hd, f, hf⟩

end DSQG.DirectedExample
