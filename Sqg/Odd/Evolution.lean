/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Basic

/-!
# Reflection symmetry of the periodic dissipative flow

Reflection reverses the orientation of each Fourier interaction. A sign
change of the scalar compensates for this reversal in the time derivative
and in the dissipative term. Uniqueness then propagates odd initial data.
-/

@[expose] public section
noncomputable section
namespace DSQG.North
open Set

private def evolFlip : Mode ≃ Mode where
  toFun := flip
  invFun := flip
  left_inv := by intro k; simp [flip]
  right_inv := by intro k; simp [flip]

private theorem evolRadius (k : Mode) : radius (flip k) = radius k := by
  simp [radius, flip]

private theorem evolCoupling (p q : Mode) : coupling (flip p) (flip q) = -coupling p q := by
  rw [coupling, coupling, evolRadius]
  simp only [wedge, flip, Int.cast_neg]
  ring

private def evolField (a : Field) : Field := fun k => -a (flip k)

private theorem evolInteraction (a : Field) (k p : Mode) :
    interaction (evolField a) (evolField a) k p = -interaction a a (flip k) (flip p) := by
  have h : flip k - flip p = flip (k - p) := by
    ext <;> simp [flip]
    ring
  rw [interaction, interaction, h, evolCoupling, Complex.ofReal_neg]
  unfold evolField
  ring

private theorem evolSolves {a : Field} {f : History} {β ν S : ℝ} (hf : Solves β ν a f S) :
    Solves β ν (evolField a) (fun s => evolField (f s)) S := by
  refine ⟨hf.pos, by rw [hf.initial], ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hz, hr⟩ := hf.reality t ht
    constructor
    · have hzero : flip 0 = 0 := by simp [flip]
      simp [evolField, hzero, hz]
    · intro k
      have hneg : flip (-k) = -flip k := by simp [flip]
      rw [evolField, evolField, hneg, hr, star_neg]
  · intro m
    obtain ⟨b, hb, h⟩ := hf.rapid m
    refine ⟨b ∘ evolFlip, evolFlip.summable_iff.mpr hb, ?_⟩
    intro t ht k
    change (1 + radius k) ^ m * ‖-f t (flip k)‖ ≤ b (flip k)
    simpa only [evolRadius, norm_neg] using h t ht (flip k)
  · intro t ht k
    obtain ⟨z, hz, hd⟩ := hf.equation t ht (flip k)
    refine ⟨-z, ?_, ?_⟩
    · apply (evolFlip.hasSum_iff.mpr hz.neg).congr_fun
      intro p
      exact evolInteraction (f t) k p
    · have hr : decayRate β ν (flip k) = decayRate β ν k := by
        rw [decayRate, decayRate, evolRadius]
      rw [hr] at hd
      change HasDerivWithinAt (fun s => -f s (flip k))
        (-z - (decayRate β ν k : ℂ) * (-f t (flip k))) (Icc 0 S) t
      exact hd.neg.congr_deriv (by ring)

/-- Oddness in the second spatial coordinate holds through both endpoints
of the classical lifespan segment. -/
theorem anti_solves {a : Field} {f : History} {β ν S : ℝ}
    (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ha : anti a)
    (t : ℝ) (ht : t ∈ Icc 0 S) : anti (f t) := by
  have hi : evolField a = a := by
    funext k
    rw [evolField, ha, neg_neg]
  have hg := evolSolves hf
  rw [hi] at hg
  have he := hf.unique hb hu hn _ hg ht
  intro k
  exact neg_eq_iff_eq_neg.mp (congrFun he k)

end DSQG.North
