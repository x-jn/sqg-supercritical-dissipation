/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Defs

/-!
# Translation by a half-period in the second coordinate

The multiplier is +1 on even second indices and −1 on odd ones.
It intertwines each convolution summand, so uniqueness propagates
invariance under this translation on the entire closed time interval.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear

private def halfShift (a : Field) : Field :=
  fun k => if (2 : ℤ) ∣ k.2 then a k else -a k

private theorem halfShift_interaction (a : Field) (k p : Mode) :
    interaction (halfShift a) (halfShift a) k p =
      if (2 : ℤ) ∣ k.2 then interaction a a k p else -interaction a a k p := by
  have hs : (k - p).2 = k.2 - p.2 := rfl
  simp only [interaction, halfShift, hs]
  split_ifs <;> first | omega | ring

private theorem halfShift_solves {β ν S : ℝ} {a : Field} {f : History}
    (hf : Solves β ν a f S) :
    Solves β ν (halfShift a) (fun t => halfShift (f t)) S := by
  refine ⟨hf.pos, by rw [hf.initial], ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hz, hr⟩ := hf.reality t ht
    constructor
    · simp [halfShift, hz]
    · intro k
      have hs : (-k).2 = -k.2 := rfl
      simp only [halfShift, hs, dvd_neg, hr]
      split <;> simp
  · intro m
    obtain ⟨b, hb, hm⟩ := hf.rapid m
    refine ⟨b, hb, ?_⟩
    intro t ht k
    have he : ‖halfShift (f t) k‖ = ‖f t k‖ := by
      unfold halfShift
      split <;> simp
    rw [he]
    exact hm t ht k
  · intro t ht k
    obtain ⟨z, hz, hd⟩ := hf.equation t ht k
    by_cases hk : (2 : ℤ) ∣ k.2
    · refine ⟨z, ?_, ?_⟩
      · apply hz.congr_fun
        intro p
        rw [halfShift_interaction, ite_eq_left hk]
      · simpa only [halfShift, ite_eq_left hk] using hd
    · refine ⟨-z, ?_, ?_⟩
      · apply hz.neg.congr_fun
        intro p
        rw [halfShift_interaction, ite_eq_right hk]
      · simp only [halfShift, ite_eq_right hk]
        exact hd.neg.congr_deriv (by ring)

/-- Every odd second Fourier index stays absent, including at both endpoints. -/
theorem evenLines_solves {β ν S t : ℝ} {a : Field} {f : History}
    (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : evenLines a) (ht : t ∈ Set.Icc 0 S) : evenLines (f t) := by
  have hi : halfShift a = a := by
    funext k
    by_cases hk : (2 : ℤ) ∣ k.2
    · rw [halfShift, ite_eq_left hk]
    · rw [halfShift, ite_eq_right hk, ha k hk, neg_zero]
  have hg := halfShift_solves hf
  rw [hi] at hg
  have he : halfShift (f t) = f t := hf.unique hb hu hn _ hg ht
  intro k hk
  have h := congrFun he k
  rw [halfShift, ite_eq_right hk] at h
  exact CharZero.neg_eq_self_iff.mp h

/-- The only unit modes transverse to the horizontal axis have second index ±1. -/
theorem parity {β ν S t : ℝ} {a : Field} {f : History}
    (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : evenLines a) (ht : t ∈ Set.Icc 0 S) : transverse (f t) 0 := by
  intro k hr hk
  have h : |k.2| ≤ (1 : ℤ) := by exact_mod_cast (abs_snd_le_radius k).trans_eq hr
  have ho : ¬ (2 : ℤ) ∣ k.2 := by
    obtain ⟨hl, hu'⟩ := abs_le.mp h
    omega
  rw [evenLines_solves hf hb hu hn ha ht k ho, norm_zero]

end DSQG.Shear
