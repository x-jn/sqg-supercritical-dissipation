/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # First contact with a constant level -/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology

/-- An interior contact inequality suffices for a non-strict bound at the
closed right endpoint. No assertion on the derivative outside the interval
is needed. -/
theorem barrier {E : ℝ → ℝ} {S B : ℝ} (hS : 0 < S)
    (hc : ContinuousOn E (Icc 0 S)) (h₀ : E 0 < B)
    (hd : ∀ t ∈ Ioo 0 S, E t = B → ∃ d, HasDerivAt E d t ∧ d < 0) :
    E S ≤ B := by
  by_contra! he
  obtain ⟨u, hu, hEu⟩ := intermediate_value_Ioo hS.le hc (show B ∈ Ioo (E 0) (E S) from ⟨h₀, he⟩)
  have hclosed : IsClosed {r | r ∈ Icc 0 S ∧ B ≤ E r} :=
    isClosed_Icc.isClosed_le continuousOn_const hc
  let A := {r | r ∈ Icc 0 S ∧ B ≤ E r}
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
  obtain ⟨t, ht, hmin⟩ := hk.exists_isLeast ⟨u, Ioo_subset_Icc_self hu, hEu.ge⟩
  have htu : t ≤ u := hmin ⟨Ioo_subset_Icc_self hu, hEu.ge⟩
  have ht0 : 0 < t := ht.1.1.lt_of_ne (by
    intro h
    exact h₀.not_ge (h.symm ▸ ht.2))
  have htS := htu.trans_lt hu.2
  have hEt : E t = B := by
    apply le_antisymm _ ht.2
    by_contra! hgt
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo ht0.le
      (hc.mono (Icc_subset_Icc_right htS.le)) (show B ∈ Ioo (E 0) (E t) from ⟨h₀, hgt⟩)
    exact hv.2.not_ge (hmin ⟨⟨hv.1.le, (hv.2.trans htS).le⟩, hv'.ge⟩)
  obtain ⟨d, hder, hd0⟩ := hd t ⟨ht0, htS⟩ hEt
  have hs := (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually
    (eventually_lt_nhds hd0)
  have hi : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo 0 t := Ioo_mem_nhdsLT ht0
  obtain ⟨r, hr, hsl⟩ := (hi.and hs).exists
  have hrB : E r ≤ B := le_of_not_gt (fun h =>
    hr.2.not_ge (hmin ⟨⟨hr.1.le, (hr.2.trans htS).le⟩, h.le⟩))
  change slope E t r < 0 at hsl
  rw [slope_def_field, hEt] at hsl
  exact hsl.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr hrB) (sub_nonpos.mpr hr.2.le))

end DSQG
