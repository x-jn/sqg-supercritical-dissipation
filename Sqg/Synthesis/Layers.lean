/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Comparison

/-!
# Iterating an explicit large-data stability estimate

The reference at each step is an actual unforced SQG solution. The input
inequalities for each added perturbation involve only the two initial data,
the parameters and the previously obtained constants.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set

/-- Existence of a global solution with exponential first-moment and
fifth Sobolev bounds. The constants G and H bound the unsquared norms. -/
def Decays (β ν G H : ℝ) (a : Field) : Prop :=
  ∃ f, Global β ν a f ∧
    (∀ t, 0 ≤ t → (∑' k, weight 1 k * ‖f t k‖) ≤ G*Real.exp (-(ν*t))) ∧
    ∀ t, 0 ≤ t → sob 5 (f t) ≤ (H*Real.exp (-(ν*t)))^2

variable {β ν N A c R L G H : ℝ} {a b : Field}

theorem InBasin.decays (hi : InBasin β ν N A a) (ha : Datum a)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hc : 1 ≤ c) (hβc : 3 ≤ c^β) :
    Decays β ν (32896*(c^2*A)) (512*(c*N)^3*(c^2*A)) a := by
  obtain ⟨f,hf,_⟩ := global_of_basin hβ hu hn ha hi
  refine ⟨f,hf,fun t ht => ?_,fun t ht => ?_⟩
  · rw [mul_assoc]
    exact (hf (t+1) (by linarith)).1.basin_gradient_decay hβ hu hn hi hc hβc ⟨ht, by linarith⟩
  · rcases ht.eq_or_lt with h|h
    · have hN := zero_lt_one.trans_le hi.1
      have hA := hi.2.1
      rw [← h, (hf 1 one_pos).1.initial, mul_zero, neg_zero, Real.exp_zero, mul_one]
      refine hi.2.2.2.2.2.le.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      exact (le_mul_of_one_le_left (by positivity : 0 ≤ 512*N^3*A)
        (one_le_pow₀ hc (n := 5))).trans_eq (by ring)
    · rw [mul_assoc (512*(c*N)^3)]
      exact (hf t h).1.basin_sob_decay hβ hu hn hi hc hβc

/-- A perturbation theorem with an arbitrary frequency scale R. Applying
the theorem repeatedly only requires new inequalities at time zero. -/
theorem Decays.perturb (ha : Decays β ν G H a) (hb : Datum b)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hR : 1 ≤ R) (hL : 0 < L) (hsmall : 2^24 * L + 3*ν ≤ ν*R^β)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hGL : G ≤ L) (hHL : H ≤ R^3*L)
    (hd : R^4 * mass (b-a) * Real.exp (2*G/ν) ≤ L^2)
    (hs : sob 5 b < (256*R^3*L)^2) :
    Decays β ν (32897*L) (256*R^3*L) b := by
  obtain ⟨f,hf,hgrad,hsob⟩ := ha
  have bound {g : History} {S : ℝ} (hg : Solves β ν b g S) :
      sob 5 (g S) ≤ (256*R^3*L*Real.exp (-(ν*S)))^2 :=
    Relative.sob_bound (hf S hg.pos).1 hg hβ hu hn hR hL hsmall hG hH hGL hHL
      (fun s h => hgrad s h.1) (fun s h => hsob s h.1) hd hs
  have hpos := zero_lt_one.trans_le hR
  have hbound : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ S : ℝ, 0 < S → S < T →
      ∀ g : History, Solves β ν b g S → sob 5 (g S) ≤ M := by
    refine fun _ _ => ⟨(256*R^3*L)^2,fun S hS _ _ hg => (bound hg).trans ?_⟩
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn.le hS.le)))) 2
  obtain ⟨g,hg⟩ := global_of_sob_bound (uniform_local hβ hu hn)
    (fun h => h.unique hβ hu hn) hb hbound
  have hgs (t : ℝ) (ht : 0 ≤ t) : sob 5 (g t) ≤ (256*R^3*L*Real.exp (-(ν*t)))^2 := by
    rcases ht.eq_or_lt with h|h
    · rw [← h, (hg 1 one_pos).1.initial, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hs.le
    · exact bound (hg t h).1
  refine ⟨g,hg,fun t ht => ?_,hgs⟩
  have ht' : 0 < t+1 := by linarith
  exact Relative.gradient_bound (hf (t+1) ht').1 (hg (t+1) ht').1 hβ hu hn hR hL
    hG hH hGL hHL (fun s h => hgrad s h.1) (fun s h => hsob s h.1) hd
    ⟨ht, by linarith⟩ (hgs t ht)

/-- The output controls both physical fields and their spatial derivatives
on the unique global trajectory. -/
theorem Decays.physical (ha : Decays β ν G H a) :
    ∃ f, Global β ν a f ∧ ∀ t, 0 ≤ t → ∀ x,
      |scalar (f t) x| ≤ G*Real.exp (-(ν*t)) ∧ ‖flow (f t) x‖ ≤ G*Real.exp (-(ν*t)) ∧
      ‖fderiv ℝ (scalar (f t)) x‖ ≤ 2*(G*Real.exp (-(ν*t))) ∧
      ‖fderiv ℝ (flow (f t)) x‖ ≤ 2*(G*Real.exp (-(ν*t))) := by
  obtain ⟨f,hf,hgrad,_⟩ := ha
  refine ⟨f,hf,fun t ht x => ?_⟩
  have h := (hf (t+1) (by linarith)).1.datum_at (t := t) ⟨ht, by linarith⟩
  exact h.physical_bounds (hgrad t ht) x

end DSQG
