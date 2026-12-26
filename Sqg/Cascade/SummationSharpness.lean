/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Summation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Tauto

/-!
# The limiting exponent for dyadic summation

The estimate on the truncated cubic moments has a genuine restriction
β > 1/2. A single cosine forces this restriction and determines the order
of the best constant as β decreases to 1/2.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Summation

private lemma unit_modes (β : ℝ) :
    ∃ a : Field, Datum a ∧ critical β a = 2 ∧ ∀ N : ℝ, 1 ≤ N → Y N a = 2 := by
  let p : Mode := (1, 0)
  let s : Finset Mode := {p, -p}
  let a : Field := fun k => if k ∈ s then 1 else 0
  have hcard : s.card = 2 := by dsimp [s, p]; decide
  have hr (k : Mode) (hk : k ∈ s) : radius k = 1 := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> norm_num [p, radius]
  have hs (k : Mode) : -k ∈ s ↔ k ∈ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have ha : Datum a := by
    refine ⟨⟨?_, fun k => ?_⟩, fun m => ?_⟩
    · exact ite_eq_right (fun hk => by simpa using hr 0 hk)
    · simp [a, hs k]
    · exact summable_of_ne_finset_zero (s := s) (fun k hk => by simp [a, hk])
  have he (W : Mode → ℝ) (hw : ∀ k ∈ s, W k = 1) : energy W a = 2 := by
    unfold energy
    rw [tsum_eq_sum (s := s) (fun k hk => by simp [a, hk])]
    calc
      _ = ∑ _k ∈ s, (1 : ℝ) := Finset.sum_congr rfl (fun k hk => by simp [a, hk, hw k hk])
      _ = 2 := by simp [hcard]
  refine ⟨a, ha, he _ (fun k hk => by simp [hr k hk]), fun N hN => ?_⟩
  exact he _ (fun k hk => by simp [w, hr k hk, min_eq_left hN])

/-- A bound for every finite family of scales forces a lower bound
on the coefficient, even when tested only on a fixed cosine. -/
theorem factor_necessary {β C : ℝ}
    (h : ∀ a : Field, Datum a → ∀ s : Finset ℕ,
      ∑ j ∈ s, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j) ≤ C * critical β a) :
    1/2 < β ∧ (2:ℝ)^(2*β-1) / ((2:ℝ)^(2*β-1) - 1) ≤ C := by
  obtain ⟨a, ha, hc, hy⟩ := unit_modes β
  let q := 2*β - 1
  let D := (2:ℝ)^q
  have hd : 0 < D := by unfold D; positivity
  have hgeom (s : Finset ℕ) : ∑ j ∈ s, (D⁻¹)^j ≤ C := by
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 2)
    rw [Finset.sum_mul]
    refine le_trans ?_ ((h a ha s).trans_eq (by rw [hc]))
    apply Finset.sum_le_sum
    intro j _
    rw [hy _ (one_le_pow₀ (by norm_num)), normScale, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num), inv_pow, div_eq_mul_inv]
    exact (mul_comm _ _).le
  have hb : 1/2 < β := by
    by_contra! hβ
    have hle : D ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by unfold q; linarith)
    have h₁ : 1 ≤ D⁻¹ := (one_le_inv₀ hd).mpr hle
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hmin : ∑ _j ∈ Finset.range n, (1 : ℝ) ≤ C := by
      exact (Finset.sum_le_sum (fun j _ => one_le_pow₀ (n := j) h₁)).trans (hgeom _)
    exact hn.not_ge (by simpa using hmin)
  have ht : 1 < D := Real.one_lt_rpow (by norm_num) (by unfold q; linarith)
  have ht' : D⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hs := (summable_geometric_of_lt_one (inv_nonneg.mpr hd.le) ht').tsum_le_of_sum_le hgeom
  rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hd.le) ht'] at hs
  refine ⟨hb, le_trans ?_ hs⟩
  change D / (D - 1) ≤ (1 - D⁻¹)⁻¹
  have hdiff : 1 - D⁻¹ = (D - 1) / D := by
    rw [sub_div, div_self hd.ne', one_div]
  rw [hdiff, inv_div]

theorem bounded_iff {β : ℝ} (hu : β ≤ 1) :
    (∃ C : ℝ, ∀ a : Field, Datum a → ∀ s : Finset ℕ,
      ∑ j ∈ s, Y ((2:ℝ)^j) a / normScale β ((2:ℝ)^j) ≤ C * critical β a) ↔ 1/2 < β := by
  constructor
  · rintro ⟨C, h⟩
    exact (factor_necessary h).1
  · intro hb
    exact ⟨_, fun _ ha => critical_sum_gt_half hb hu ha.2⟩

end DSQG.Cascade.Summation
