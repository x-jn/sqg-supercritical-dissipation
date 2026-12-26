/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Comparison
import Mathlib.Data.Fintype.Lattice
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Finite families of scalar barriers

Differentiability of the maximum over components is never required.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

/-- Take the maximum over components as well as the space and time variables
before using the sign of the derivative of the selected component. -/
theorem finite_comparison_on_square {ι : Type*} [Finite ι] [Nonempty ι]
    {G : ι → ℝ → Point → ℝ} {M s t : ℝ} (hst : s ≤ t)
    (hc : ∀ i, ContinuousOn (fun z : ℝ × Point => G i z.1 z.2) (Icc s t ×ˢ periodSquare))
    (hp : ∀ i r, r ∈ Icc s t → ∀ x, ∃ y ∈ periodSquare, G i r y = G i r x)
    (hd : ∀ i r, r ∈ Icc s t → s < r → ∀ x, M < G i r x →
      (∀ j y, G j r y ≤ G i r x) → ∃ d : ℝ, d ≤ 0 ∧
        HasDerivWithinAt (fun u => G i u x) d (Icc s t) r)
    (h₀ : ∀ i x, G i s x ≤ M) (k : ι) (x : Point) : G k t x ≤ M := by
  rcases hst.eq_or_lt with e | hst
  · subst t; exact h₀ k x
  by_contra! hgt
  let ε := (G k t x - M) / (2 * (t - s))
  have he : 0 < ε := div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two (sub_pos.mpr hst))
  have heq : ε * (2 * (t - s)) = G k t x - M :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two (sub_pos.mpr hst)).ne'
  have hε : M - ε * s < G k t x - ε * t := by linarith
  let Q := fun (j : ι) (z : ℝ × Point) => G j z.1 z.2 - ε * z.1
  have hcQ (j : ι) : ContinuousOn (Q j) (Icc s t ×ˢ periodSquare) :=
    (hc j).sub (continuousOn_const.mul continuousOn_fst)
  choose P hP hmax using (fun j => (isCompact_Icc.prod periodSquare_compact).exists_isMaxOn
    ((nonempty_Icc.mpr hst.le).prod periodSquare_nonempty) (hcQ j))
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => Q j (P j))
  let r := (P i).1
  let y := (P i).2
  have hr : r ∈ Icc s t := (hP i).1
  have bound (j : ι) (u : ℝ) (hu : u ∈ Icc s t) (z : Point) :
      G j u z - ε * u ≤ G i r y - ε * r := by
    obtain ⟨w, hw, hwz⟩ := hp j u hu z
    rw [← hwz]
    exact (isMaxOn_iff.mp (hmax j) (u,w) ⟨hu,hw⟩).trans (hi j)
  have hb := bound k t (right_mem_Icc.mpr hst.le) x
  have hrs : s < r := by
    refine hr.1.lt_of_ne ?_
    intro hsr
    rw [← hsr] at hb
    exact (not_le_of_gt hε) (hb.trans (sub_le_sub_right (h₀ i y) _))
  have hMy : M < G i r y := by
    linarith only [hb, mul_le_mul_of_nonneg_left hrs.le he.le, hε]
  obtain ⟨d, hd₀, hder⟩ := hd i r hr hrs y hMy
    (fun j z => (sub_le_sub_iff_right _).mp (bound j r hr z))
  have hm : IsMaxOn (fun u => G i u y - ε * u) (Icc s t) r :=
    isMaxOn_iff.mpr (fun u hu => bound i u hu y)
  have hD := hder.sub ((hasDerivWithinAt_id r (Icc s t)).const_mul ε)
  have hv := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc s t).segment_subset hr (left_mem_Icc.mpr hst.le))
  have hnon := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hD.hasFDerivWithinAt hv
  have hsneg : s - r < 0 := sub_neg.mpr hrs
  have hdneg : d - ε * 1 < 0 := by linarith
  exact (mul_pos_of_neg_of_neg hsneg hdneg).not_ge (by simpa using hnon)

end DSQG
