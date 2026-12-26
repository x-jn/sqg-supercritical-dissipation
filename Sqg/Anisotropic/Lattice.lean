/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Basic
public import Sqg.GalerkinODE
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Persistence of the vertical frequency sublattice

The complement of the sublattice solves a differential inequality in the
actual Galerkin box. Its Lipschitz constant may depend on the whole box, the
trajectory and the time interval. Only vanishing of its initial value matters.
-/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic

open Set Metric GalerkinODE
open scoped Classical

/-- Every nonzero vertical frequency in the grid has magnitude at least L. -/
theorem vert_min {L : ℕ} {k : Mode} (hg : grid L k) (hk : k.2 ≠ 0) :
    (L : ℝ) ≤ radius k := by
  have hl : L ≤ k.2.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natCast_dvd.mp hg)
  have hr : (L : ℝ) ≤ (k.2.natAbs : ℝ) := Nat.cast_le.mpr hl
  rw [Nat.cast_natAbs, Int.cast_abs] at hr
  exact hr.trans (abs_snd_le_radius k)

private def off (L : ℕ) {n : ℕ} (x : Space n) : Space n :=
  fun i => if grid L i.val then 0 else x i

private theorem off_norm {n : ℕ} (L : ℕ) (x : Space n) : ‖off L x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  by_cases hi : grid L i.val
  · simp [off, hi]
  · simpa only [off, ite_eq_right hi] using norm_le_pi_norm x i

private theorem on_norm {n : ℕ} (L : ℕ) (x : Space n) : ‖x - off L x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  by_cases hi : grid L i.val
  · simpa only [Pi.sub_apply, off, ite_eq_left hi, sub_zero] using norm_le_pi_norm x i
  · simp [off, hi]

private theorem off_sub {n : ℕ} (L : ℕ) (x y : Space n) :
    off L (x-y) = off L x - off L y := by
  funext i
  by_cases hi : grid L i.val <;> simp [off, hi]

/-- For inputs supported in the grid, the projected field and the Galerkin
vector field both vanish at all missing frequencies. -/
private theorem off_vector {n : ℕ} (β ν : ℝ) (L : ℕ) (x : Space n)
    (hx : ∀ i : ↥(box n), ¬grid L i.val → x i = 0) :
    off L (vector β ν n x) = 0 := by
  have hr (k : Mode) (hk : ¬grid L k) : GalerkinODE.read n k x = 0 := by
    by_cases h : k ∈ box n
    · simpa only [GalerkinODE.read, dite_eq_left h, ContinuousLinearMap.proj_apply] using hx ⟨k,h⟩ hk
    · simp [GalerkinODE.read, h]
  have hz (k : Mode) (hk : ¬grid L k) : field x k = 0 := by
    have hn : ¬grid L (-k) := by simpa [grid] using hk
    have hne : k ≠ 0 := by
      intro h
      exact hk (by simp [grid, h])
    simp [field_apply _ _ hne, hr k hk, hr (-k) hn]
  funext i
  by_cases hi : grid L i.val
  · simp [off, hi]
  have ha : adv (field x) (field x) i.val = 0 := by
    rw [adv_box (field_support _)]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : grid L p
    · have hq : ¬grid L (i.val-p) := by
        intro h
        apply hi
        unfold grid at h hp ⊢
        simpa only [Prod.snd_sub, sub_add_cancel] using dvd_add h hp
      simp [interaction, hz _ hq]
    · simp [interaction, hz p hp]
  simp [off, hi, vector, GalerkinODE.restrict, rhs, ha, hz _ hi]

/-- Galerkin solutions preserve the sublattice of the initial datum. The
claim is independent of the sign or exponent of the linear multiplier. -/
theorem lattice {β ν S : ℝ} {a : Field} {n L : ℕ} {f : History}
    (hf : Galerkin β ν a n f S) (ha : ∀ k, a k ≠ 0 → grid L k) :
    ∀ t ∈ Set.Icc 0 S, ∀ k, f t k ≠ 0 → grid L k := by
  let x : ℝ → Space n := fun t => GalerkinODE.restrict n (f t)
  let V := vector β ν n
  have hx (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt x (V (x t)) (Icc 0 S) t := by
    have he : field (x t) = f t :=
      (field_restrict n (hf.reality t ht)).trans (hf.support t ht)
    apply hasDerivWithinAt_pi.mpr
    intro i
    change HasDerivWithinAt (fun s => f s i.val) (rhs β ν (field (x t)) i.val) _ _
    rw [he]
    simpa only [cut, ite_eq_left (mem_box.mp i.property)] using hf.ode t ht i.val
  have hy (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt (fun s => off L (x s)) (off L (V (x t))) (Icc 0 S) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    by_cases hi : grid L i.val
    · simp only [off, ite_eq_left hi]
      exact hasDerivWithinAt_const _ _ _
    · simpa only [off, ite_eq_right hi] using hasDerivWithinAt_pi.mp (hx t ht) i
  have hc : ContinuousOn x (Icc 0 S) := fun t ht => (hx t ht).continuousWithinAt
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨K,hK⟩ := (vector_smooth β ν n).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Space n) R) (isCompact_closedBall _ _)
  have hzero : off L (x 0) = 0 := by
    funext i
    by_cases hi : grid L i.val
    · simp [off, hi]
    · have h : a i.val = 0 := Classical.byContradiction fun h => hi (ha i.val h)
      simp [off, hi, x, GalerkinODE.restrict, hf.initial, cut, mem_box.mp i.property, h]
  have hbound (t : ℝ) (ht : t ∈ Ico 0 S) : ‖off L (V (x t))‖ ≤ (K : ℝ) * ‖off L (x t)‖ := by
    have hr := hR t (Ico_subset_Icc_self ht)
    have h₁ : x t ∈ closedBall 0 R := by simpa only [mem_closedBall, dist_zero_right] using hr
    have h₂ : x t - off L (x t) ∈ closedBall 0 R := by
      simpa only [mem_closedBall, dist_zero_right] using (on_norm L (x t)).trans hr
    have hv : off L (V (x t - off L (x t))) = 0 :=
      off_vector β ν L _ (by intro i hi; simp [off, hi])
    have hLip := hK.dist_le_mul _ h₁ _ h₂
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel] at hLip
    have h := (off_norm L (V (x t) - V (x t - off L (x t)))).trans hLip
    rwa [off_sub, hv, sub_zero] at h
  have hvan := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t => off L (x t)) (f' := fun t => off L (V (x t)))
    (fun t ht => (hy t ht).continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hzero hbound
  intro t ht k hk
  have hm : k ∈ box n := Classical.byContradiction fun h => hk (outside_zero (hf.support t ht) h)
  by_contra hg
  exact hk (by simpa [off, x, GalerkinODE.restrict, hg] using congrFun (hvan t ht) ⟨k,hm⟩)

end DSQG.Anisotropic
