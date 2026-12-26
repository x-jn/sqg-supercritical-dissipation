/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Extremum
public import Sqg.Transport.PDE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-contact comparison on closed time intervals

An arbitrarily small linear penalty puts the time maximum strictly after
the initial time. The tangent cone of the time interval still contains the
vector pointing to the initial time if the maximum is at the final endpoint.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a : Field} {β ν S s t : ℝ} {f : History}

theorem Solves.scalar_on_square (hf : Solves β ν a f S) :
    ContinuousOn (fun z : ℝ × Point => scalar (f z.1) z.2) (Icc 0 S ×ˢ periodSquare) := by
  obtain ⟨u, hu, h⟩ := hf.rapid 0
  have hc : ContinuousOn (fun z : ℝ × Point => synth (f z.1) z.2) (Icc 0 S ×ˢ periodSquare) := by
    refine continuousOn_tsum (f := fun k (z : ℝ × Point) => f z.1 k * phase k z.2) ?_ hu ?_
    · intro k
      have hp : Continuous (fun z : ℝ × Point => phase k z.2) := by unfold phase; fun_prop
      have ht : ContinuousOn (fun t => f t k) (Icc 0 S) := by
        intro t ht
        obtain ⟨_, _, hd⟩ := hf.equation t ht k
        exact hd.continuousWithinAt
      exact (ht.comp (s := Icc 0 S ×ˢ periodSquare) continuousOn_fst fun z hz => hz.1).mul hp.continuousOn
    · intro k z hz
      simpa only [norm_mul, norm_phase, mul_one, pow_zero, one_mul] using h z.1 hz.1 k
  exact Complex.continuous_re.comp_continuousOn hc

/-- Comparison at spatial maxima on a compact periodic cell. Reduction to
the square is explicit, so the maximum is over the entire universal cover. -/
theorem comparison_on_square_of_gt {G : ℝ → Point → ℝ} {M : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn (fun z : ℝ × Point => G z.1 z.2) (Icc s t ×ˢ periodSquare))
    (hp : ∀ r ∈ Icc s t, ∀ x, ∃ y ∈ periodSquare, G r y = G r x)
    (hd : ∀ r ∈ Icc s t, s < r → ∀ x, M < G r x → (∀ y, G r y ≤ G r x) → ∃ d : ℝ, d ≤ 0 ∧
      HasDerivWithinAt (fun u => G u x) d (Icc s t) r)
    (h₀ : ∀ x, G s x ≤ M) (x : Point) : G t x ≤ M := by
  rcases hst.eq_or_lt with e | hst
  · subst t; exact h₀ x
  by_contra! hgt
  let ε := (G t x - M) / (2 * (t - s))
  have he : 0 < ε := div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two (sub_pos.mpr hst))
  have heq : ε * (2 * (t - s)) = G t x - M :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two (sub_pos.mpr hst)).ne'
  have hε : M - ε * s < G t x - ε * t := by linarith
  let Q := fun z : ℝ × Point => G z.1 z.2 - ε * z.1
  have hcQ : ContinuousOn Q (Icc s t ×ˢ periodSquare) :=
    hc.sub (continuousOn_const.mul continuousOn_fst)
  obtain ⟨⟨r,y⟩, ⟨hr,hy⟩, hmax⟩ := (isCompact_Icc.prod periodSquare_compact).exists_isMaxOn
    ((nonempty_Icc.mpr hst.le).prod periodSquare_nonempty) hcQ
  change r ∈ Icc s t at hr
  have bound (u : ℝ) (hu : u ∈ Icc s t) (z : Point) :
      G u z - ε * u ≤ G r y - ε * r := by
    obtain ⟨w, hw, hwz⟩ := hp u hu z
    rw [← hwz]
    exact isMaxOn_iff.mp hmax (u,w) ⟨hu,hw⟩
  have hrs : s < r := by
    refine hr.1.lt_of_ne ?_
    intro hsr
    have h' := bound t (right_mem_Icc.mpr hst.le) x
    rw [← hsr] at h'
    exact (not_le_of_gt hε) (h'.trans (sub_le_sub_right (h₀ y) _))
  have hMy : M < G r y := by
    have hb := bound t (right_mem_Icc.mpr hst.le) x
    have he' := mul_le_mul_of_nonneg_left hrs.le he.le
    linarith only [hb, he', hε]
  obtain ⟨d, hd₀, hder⟩ := hd r hr hrs y hMy fun z => (sub_le_sub_iff_right _).mp (bound r hr z)
  have hm : IsMaxOn (fun u => G u y - ε * u) (Icc s t) r := isMaxOn_iff.mpr (fun u hu => bound u hu y)
  have hD := hder.sub ((hasDerivWithinAt_id r (Icc s t)).const_mul ε)
  have hv := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc s t).segment_subset hr (left_mem_Icc.mpr hst.le))
  have hnon := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hD.hasFDerivWithinAt hv
  have hsneg : s - r < 0 := sub_neg.mpr hrs
  have hdneg : d - ε * 1 < 0 := by linarith
  exact (mul_pos_of_neg_of_neg hsneg hdneg).not_ge (by simpa using hnon)

/-- The unweighted version applies when all maxima have nonpositive derivative. -/
theorem comparison_on_square {G : ℝ → Point → ℝ} {M : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn (fun z : ℝ × Point => G z.1 z.2) (Icc s t ×ˢ periodSquare))
    (hp : ∀ r ∈ Icc s t, ∀ x, ∃ y ∈ periodSquare, G r y = G r x)
    (hd : ∀ r ∈ Icc s t, ∀ x, (∀ y, G r y ≤ G r x) → ∃ d : ℝ, d ≤ 0 ∧
      HasDerivWithinAt (fun u => G u x) d (Icc s t) r)
    (h₀ : ∀ x, G s x ≤ M) (x : Point) : G t x ≤ M :=
  comparison_on_square_of_gt hst hc hp (fun r hr _ x _ => hd r hr x) h₀ x

end DSQG
