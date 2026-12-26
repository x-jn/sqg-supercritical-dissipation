/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Barrier
public import Sqg.Endpoint.Defs

/-! # Simultaneous first contact for an infinite family of scales -/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint
open Set Filter Topology

private theorem hit_closed {E : ℕ → ℝ → ℝ} {S : ℝ} {B : ℕ → ℝ}
    (hc : ∀ j, ContinuousOn (E j) (Icc 0 S)) (n : ℕ) :
    IsClosed {t | t ∈ Icc 0 S ∧ ∃ j < n, B j ≤ E j t} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : IsClosed {t | t ∈ Icc 0 S ∧ B n ≤ E n t} :=
      isClosed_Icc.isClosed_le continuousOn_const (hc n)
    convert ih.union h using 1
    ext t
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨ht,j,hj,hj'⟩
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hh
      · exact Or.inr ⟨ht,hj'⟩
      · exact Or.inl ⟨ht,j,hh,hj'⟩
    · rintro (⟨ht,j,hj,hj'⟩ | ⟨ht,hh⟩)
      · exact ⟨ht,j,Nat.lt_succ_of_lt hj,hj'⟩
      · exact ⟨ht,n,Nat.lt_succ_self n,hh⟩

theorem simultaneous_barrier {E : ℕ → ℝ → ℝ} {S : ℝ} {B : ℕ → ℝ}
    (hS : 0 < S) (hc : ∀ j, ContinuousOn (E j) (Icc 0 S))
    (h₀ : ∀ j, E j 0 < B j)
    (htail : ∃ n, ∀ j ≥ n, ∀ t ∈ Icc 0 S, E j t < B j)
    (hd : ∀ t ∈ Ioo 0 S, (∀ i, E i t ≤ B i) → ∀ j, E j t = B j →
      ∃ d, HasDerivAt (E j) d t ∧ d < 0) :
    ∀ j, E j S ≤ B j := by
  obtain ⟨n, hn⟩ := htail
  intro i
  by_contra! he
  obtain ⟨u, hu, hEu⟩ := intermediate_value_Ioo hS.le (hc i)
    (show B i ∈ Ioo (E i 0) (E i S) from ⟨h₀ i, he⟩)
  let A := {r | r ∈ Icc 0 S ∧ ∃ j < n, B j ≤ E j r}
  have hit : ∀ t ∈ Icc 0 S, ∀ j, B j ≤ E j t → t ∈ A :=
    fun t ht j h => ⟨ht,j,lt_of_not_ge (fun h' => (hn j h' t ht).not_ge h),h⟩
  have hk : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hit_closed hc n) (fun _ h => h.1)
  have hu' := hit u (Ioo_subset_Icc_self hu) i hEu.ge
  obtain ⟨t, ht, hmin⟩ := hk.exists_isLeast ⟨u, hu'⟩
  obtain ⟨j, -, hj⟩ := ht.2
  have ht0 : 0 < t := ht.1.1.lt_of_ne (by
    intro h
    exact (h₀ j).not_ge (h.symm ▸ hj))
  have htS := (hmin hu').trans_lt hu.2
  have hEt : ∀ l, E l t ≤ B l := by
    intro l
    by_contra! hgt
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo ht0.le
      ((hc l).mono (Icc_subset_Icc_right htS.le))
      (show B l ∈ Ioo (E l 0) (E l t) from ⟨h₀ l, hgt⟩)
    exact hv.2.not_ge (hmin (hit v ⟨hv.1.le, (hv.2.trans htS).le⟩ l hv'.ge))
  obtain ⟨d, hder, hd0⟩ := hd t ⟨ht0, htS⟩ hEt j (le_antisymm (hEt j) hj)
  have hs := (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually
    (eventually_lt_nhds hd0)
  have hi : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo 0 t := Ioo_mem_nhdsLT ht0
  obtain ⟨r, hr, hsl⟩ := (hi.and hs).exists
  have hrB : E j r ≤ E j t := le_of_not_gt (fun h =>
    hr.2.not_ge (hmin (hit r ⟨hr.1.le,(hr.2.trans htS).le⟩ j (hj.trans h.le))))
  change slope (E j) t r < 0 at hsl
  rw [slope_def_field] at hsl
  exact hsl.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr hrB) (sub_nonpos.mpr hr.2.le))

end DSQG.Endpoint
