/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Local
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Tauto

/-!
# An outward-pointing triad at every sufficiently large energy

The six modes ±(3,0), ±(0,4), ±(3,4) give initial growth of the squared
order-three energy for the true equation and every box containing them.
The calculation uses only the first derivatives of the six occupied modes.
It does not propagate the growth to arbitrarily high levels from a fixed cap.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace DSQG.Triad
open GalerkinBounds GalerkinODE

def p : Mode := (3,0)
def q : Mode := (0,4)
def r : Mode := (3,4)
def modes : Finset Mode := {p,-p,q,-q,r,-r}

/-- All six Fourier coefficients are the same positive amplitude. -/
def data (m : ℝ) : Field := fun k => if k ∈ modes then (m : ℂ) else 0

private theorem mem_neg (k : Mode) : -k ∈ modes ↔ k ∈ modes := by
  simp only [modes, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
  tauto

theorem datum (m : ℝ) : Datum (data m) := by
  refine ⟨⟨?_, ?_⟩, fun _ => ?_⟩
  · simp [data, show (0 : Mode) ∉ modes by decide]
  · intro k
    by_cases hk : k ∈ modes <;> simp [data, mem_neg, hk]
  · exact summable_of_ne_finset_zero (s := modes) fun k hk => by simp [data, hk]

variable {β ν S m : ℝ} {n : ℕ} {f : History}

theorem in_box (hn : 4 ≤ n) {k : Mode} (hk : k ∈ modes) : inBox n k := by
  have h4 : inBox 4 k := by
    simp only [modes, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with h|h|h|h|h|h <;> subst k <;> decide
  have h : ((4 : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  exact ⟨h4.1.trans h, h4.2.trans h⟩

theorem supported (hn : 4 ≤ n) (m : ℝ) : cut n (data m) = data m := by
  funext k
  by_cases hk : k ∈ modes
  · simp [cut, in_box hn hk]
  · simp [cut, data, hk]

private theorem six (w : Mode → ℝ) :
    ∑ k ∈ modes, w k = w p + (w (-p) + (w q + (w (-q) + (w r + w (-r))))) := by
  unfold modes
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem even_sum (w : Mode → ℝ) (h : ∀ k, w (-k) = w k) :
    ∑ k ∈ modes, w k = 2*(w p + w q + w r) := by
  rw [six, h, h, h]
  ring

private theorem radius_p : radius p = 3 := by norm_num [p, radius]
private theorem radius_q : radius q = 4 := by norm_num [q, radius]
private theorem radius_r : radius r = 5 := by norm_num [r, radius]

private theorem p_mem : p ∈ modes := by decide
private theorem q_mem : q ∈ modes := by decide
private theorem r_mem : r ∈ modes := by decide

private def c (k i : Mode) : ℝ := if k-i ∈ modes then coupling i (k-i) else 0

private theorem neg_pair (a b : ℤ) : -(a,b) = (-a,-b) := rfl

private theorem cp : ∑ i ∈ modes, c p i = 3/5 := by
  rw [six]
  norm_num [c, coupling, radius, wedge, modes, p, q, r, Prod.mk_sub_mk, neg_pair]

private theorem cq : ∑ i ∈ modes, c q i = -8/5 := by
  rw [six]
  norm_num [c, coupling, radius, wedge, modes, p, q, r, Prod.mk_sub_mk, neg_pair]

private theorem cr : ∑ i ∈ modes, c r i = 1 := by
  rw [six]
  norm_num [c, coupling, radius, wedge, modes, p, q, r, Prod.mk_sub_mk, neg_pair]

private theorem adv_at (m : ℝ) (k : Mode) :
    adv (data m) (data m) k = (((∑ i ∈ modes, c k i) * m^2 : ℝ) : ℂ) := by
  rw [adv, tsum_eq_sum (s := modes) (fun i hi => by simp [interaction, data, hi]),
    Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : k-i ∈ modes
  · simp only [data, interaction, c, hi, h, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · simp [data, interaction, c, h]

private def occupied (a : Field) : ℝ := ∑ k ∈ modes, weight 3 k ^ 2 * ‖a k‖ ^ 2

private theorem occupied_le {a : Field} (ha : Rapid a) : occupied a ≤ sob 3 a :=
  (sob_summable ha 3).sum_le_tsum modes fun _ _ => by positivity

private theorem occupied_eq (m : ℝ) : occupied (data m) = sob 3 (data m) := by
  symm
  exact tsum_eq_sum (s := modes) fun i hi => by simp [data, hi]

theorem energy (m : ℝ) : sob 3 (data m) = 132754 * m^2 := by
  rw [← occupied_eq, occupied, even_sum _ (by intro k; simp [weight, data, mem_neg])]
  norm_num [weight, data, p_mem, q_mem, r_mem, radius_p, radius_q, radius_r,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- The positive transport coefficient is the cubic term in the derivative.
The dissipative coefficient is given exactly for every β. -/
def flux (β ν m : ℝ) : ℝ :=
  4 * m^2 * (120568/5 * m -
    ν * (4096 * (3 : ℝ)^β + 15625 * (4 : ℝ)^β + 46656 * (5 : ℝ)^β))

private theorem flux_eq (β ν m : ℝ) :
    (∑ k ∈ modes, weight 3 k ^ 2 *
      (2 * inner ℝ (data m k) (rhs β ν (data m) k))) = flux β ν m := by
  have heven (k : Mode) :
      weight 3 (-k) ^ 2 * (2 * inner ℝ (data m (-k)) (rhs β ν (data m) (-k))) =
        weight 3 k ^ 2 * (2 * inner ℝ (data m k) (rhs β ν (data m) k)) := by
    rw [inner_pair, inner_pair, (datum m).1.2, (rhs_real (datum m).1 β ν).2]
    simp only [weight, radius_neg, pair, star_star]
    simp [Complex.mul_re, mul_comm]
  rw [even_sum _ heven]
  simp only [inner_rhs, adv_at, cp, cq, cr]
  simp only [pair, data, p_mem, q_mem, r_mem,
    ↓reduceIte, weight, radius_p, radius_q, radius_r, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold flux
  ring

theorem flux_pos (hu : β ≤ 1) (hn : 0 < ν) (hm : 16*ν ≤ m) :
    0 < flux β ν m := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hr (a : ℝ) (h : 1 ≤ a) : a^β ≤ a :=
    (Real.rpow_le_rpow_of_exponent_le h hu).trans_eq (Real.rpow_one _)
  have hb : 4096 * (3 : ℝ)^β + 15625 * (4 : ℝ)^β + 46656 * (5 : ℝ)^β ≤ 308068 := by
    linarith only [hr 3 (by norm_num), hr 4 (by norm_num), hr 5 (by norm_num)]
  unfold flux
  exact mul_pos (by positivity) (by linarith only [hm, hn, mul_le_mul_of_nonneg_left hb hn.le])

private theorem grows (hu : β ≤ 1) (hn : 0 < ν) (hm : 16*ν ≤ m) (hs : 0 < S)
    (h0 : f 0 = data m) (hr : ∀ t ∈ Icc 0 S, Rapid (f t))
    (hd : ∀ k ∈ modes, HasDerivWithinAt (fun s => f s k)
      (rhs β ν (data m) k) (Icc 0 S) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), sob 3 (data m) < sob 3 (f t) := by
  have hD : ∀ k ∈ modes, HasDerivWithinAt (fun s => weight 3 k ^ 2 * ‖f s k‖ ^ 2)
      (weight 3 k ^ 2 * (2 * inner ℝ (data m k) (rhs β ν (data m) k))) (Icc 0 S) 0 := by
    intro k hk
    simpa only [h0] using ((hd k hk).norm_sq.const_mul (weight 3 k ^ 2))
  have hd' := HasDerivWithinAt.fun_sum (A := fun k s => weight 3 k ^ 2 * ‖f s k‖ ^ 2) hD
  rw [flux_eq] at hd'
  have h := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioc 0 S by simp)).mp (hd'.mono Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT hs] at h
  filter_upwards [h.eventually_const_lt (flux_pos hu hn hm), Ioc_mem_nhdsGT hs] with t h ht
  rw [slope_def_field, sub_zero] at h
  have ht' := (lt_div_iff₀ ht.1).mp h
  rw [zero_mul, sub_pos, h0] at ht'
  rw [← occupied_eq]
  exact ht'.trans_le (occupied_le (hr t ⟨ht.1.le, ht.2⟩))

theorem solution_growth (hu : β ≤ 1) (hn : 0 < ν) (hm : 16*ν ≤ m)
    (hf : Solves β ν (data m) f S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 132754 * m^2 < sob 3 (f t) := by
  rw [← energy]
  apply grows hu hn hm hf.pos hf.initial (fun _ ht => hf.rapid.atTime ht)
  intro k _
  obtain ⟨z, hz, hd⟩ := hf.equation 0 ⟨le_rfl, hf.pos.le⟩ k
  rw [← hz.tsum_eq, hf.initial] at hd
  exact hd

theorem box_growth (hu : β ≤ 1) (hn : 0 < ν) (hm : 16*ν ≤ m)
    (hn' : 4 ≤ n) (hg : Galerkin β ν (data m) n f S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 132754 * m^2 < sob 3 (f t) := by
  have h0 := hg.initial.trans (supported hn' m)
  rw [← energy]
  refine grows hu hn hm hg.pos h0 (fun t ht => (hg.support t ht) ▸ rapid_cut n (f t)) ?_
  intro k hk
  have hd := hg.ode 0 ⟨le_rfl, hg.pos.le⟩ k
  rw [h0, cut, ite_eq_left (in_box hn' hk)] at hd
  exact hd

end DSQG.Triad
