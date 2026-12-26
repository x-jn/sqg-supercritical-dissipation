/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# Extrema on the upper half of the torus
-/

@[expose] public section
noncomputable section
namespace DSQG.North

open Set Filter Topology

variable {a : Field}

/-- One compact rectangle suffices to take spatial maxima. -/
def cell : Set Point :=
  Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Real.pi

theorem cell_compact : IsCompact cell :=
  isCompact_Icc.prod isCompact_Icc

theorem cell_nonempty : cell.Nonempty :=
  ⟨(0,0), ⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩

theorem cell_sub : cell ⊆ periodSquare :=
  prod_mono (Subset.refl _) (Icc_subset_Icc_right (by linarith only [Real.pi_pos]))

theorem copy (ha : Rapid a) (x : Point) (hx : strip x) :
    ∃ y ∈ cell, y.2 = x.2 ∧ scalar a y = scalar a x := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨i, hi, _⟩ := existsUnique_add_zsmul_mem_Ico hp x.1 0
  simp only [zsmul_eq_mul, zero_add, mul_comm (i : ℝ)] at hi
  refine ⟨(x.1 + 2 * Real.pi * i,x.2), ⟨Ico_subset_Icc_self hi,hx⟩, rfl, ?_⟩
  refine Eq.trans (congrArg (scalar a) ?_) (ha.periodic x (i,0))
  ext <;> simp

theorem exists_max (ha : Rapid a) :
    ∃ y : Point, strip y ∧ ∀ z, strip z → scalar a z ≤ scalar a y := by
  obtain ⟨y, hy, hm⟩ := cell_compact.exists_isMaxOn
    cell_nonempty ha.differentiable_scalar.continuous.continuousOn
  refine ⟨y, hy.2, fun z hz => ?_⟩
  obtain ⟨w, hw, _, hwz⟩ := copy ha z hz
  exact hwz ▸ hm hw

theorem loc {g : Point → ℝ} {x : Point} (hx : x.2 ∈ Ioo (0 : ℝ) Real.pi)
    (hm : ∀ z, strip z → g z ≤ g x) : IsLocalMax g x := by
  refine Filter.eventually_of_mem
    ((continuous_snd.continuousAt (x := x)) (Ioo_mem_nhds hx.1 hx.2)) ?_
  intro z hz
  exact hm z (Ioo_subset_Icc_self hz)

variable {s t : ℝ}

theorem comparison {G : ℝ → Point → ℝ} {M : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn (fun z : ℝ × Point => G z.1 z.2) (Icc s t ×ˢ cell))
    (hp : ∀ r ∈ Icc s t, ∀ x, strip x → ∃ y ∈ cell, G r y = G r x)
    (hd : ∀ r ∈ Icc s t, s < r → ∀ x, strip x → M < G r x → (∀ y, strip y → G r y ≤ G r x) → ∃ d : ℝ, d ≤ 0 ∧
      HasDerivWithinAt (fun u => G u x) d (Icc s t) r)
    (h₀ : ∀ x, strip x → G s x ≤ M) (x : Point) (hx : strip x) : G t x ≤ M := by
  rcases hst.eq_or_lt with e | hst
  · subst t; exact h₀ x hx
  by_contra! hgt
  let ε := (G t x - M) / (2 * (t - s))
  have he : 0 < ε := div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two (sub_pos.mpr hst))
  have heq : ε * (2 * (t - s)) = G t x - M :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two (sub_pos.mpr hst)).ne'
  have hε : M - ε * s < G t x - ε * t := by linarith
  let Q := fun z : ℝ × Point => G z.1 z.2 - ε * z.1
  have hcQ : ContinuousOn Q (Icc s t ×ˢ cell) :=
    hc.sub (continuousOn_const.mul continuousOn_fst)
  obtain ⟨⟨r,y⟩, ⟨hr,hy⟩, hmax⟩ := (isCompact_Icc.prod cell_compact).exists_isMaxOn
    ((nonempty_Icc.mpr hst.le).prod cell_nonempty) hcQ
  change r ∈ Icc s t at hr
  have bound (u : ℝ) (hu : u ∈ Icc s t) (z : Point) (hz : strip z) :
      G u z - ε * u ≤ G r y - ε * r := by
    obtain ⟨w, hw, hwz⟩ := hp u hu z hz
    rw [← hwz]
    exact isMaxOn_iff.mp hmax (u,w) ⟨hu,hw⟩
  have hrs : s < r := by
    refine hr.1.lt_of_ne ?_
    intro hsr
    have h' := bound t (right_mem_Icc.mpr hst.le) x hx
    rw [← hsr] at h'
    exact (not_le_of_gt hε) (h'.trans (sub_le_sub_right (h₀ y hy.2) _))
  have hMy : M < G r y := by
    have hb := bound t (right_mem_Icc.mpr hst.le) x hx
    have he' := mul_le_mul_of_nonneg_left hrs.le he.le
    linarith only [hb, he', hε]
  obtain ⟨d, hd₀, hder⟩ := hd r hr hrs y hy.2 hMy fun z hz => (sub_le_sub_iff_right _).mp (bound r hr z hz)
  have hm : IsMaxOn (fun u => G u y - ε * u) (Icc s t) r := isMaxOn_iff.mpr (fun u hu => bound u hu y hy.2)
  have hD := hder.sub ((hasDerivWithinAt_id r (Icc s t)).const_mul ε)
  have hv := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc s t).segment_subset hr (left_mem_Icc.mpr hst.le))
  have hnon := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hD.hasFDerivWithinAt hv
  have hsneg : s - r < 0 := sub_neg.mpr hrs
  have hdneg : d - ε * 1 < 0 := by linarith
  exact (mul_pos_of_neg_of_neg hsneg hdneg).not_ge (by simpa using hnon)

end DSQG.North
