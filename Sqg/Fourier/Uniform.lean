/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier
public import Sqg.Fourier.Time
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Uniform decay for smooth histories

Space and time derivatives are taken on a closed cylinder. The time
derivative at either endpoint is the derivative within the interval.
The polynomial bounds obtained here are uniform on the entire cylinder.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set
open scoped ContDiff

abbrev PhysicalPath := ℝ → Point → ℝ

def JointlySmooth (f : PhysicalPath) (S : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ univ)

variable {S t : ℝ} {f g : PhysicalPath}

theorem JointlySmooth.at_time (hf : JointlySmooth f S) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ (f t) := by
  have h : ContDiffOn ℝ ∞ (fun x : Point => (t,x)) univ :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  unfold JointlySmooth at hf
  have hc := hf.comp h (fun x _ => ⟨ht,mem_univ x⟩)
  exact contDiffOn_univ.mp hc

theorem JointlySmooth.spatial (hf : JointlySmooth f S) (hS : 0 < S) (v : Point) :
    JointlySmooth (fun t x => fderiv ℝ (f t) x v) S := by
  have hu : UniqueDiffOn ℝ (Icc 0 S ×ˢ (univ : Set Point)) :=
    (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  unfold JointlySmooth at hf ⊢
  refine ((hf.fderivWithin hu (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ),v)))).congr ?_
  rintro ⟨t,x⟩ h
  have hm : MapsTo (fun y : Point => (t,y)) univ (Icc 0 S ×ˢ univ) :=
    fun y _ => ⟨h.1, mem_univ y⟩
  have hh := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  have he := ((hf.differentiableOn (by simp)) (t,x) h).hasFDerivWithinAt.comp x
    hh.hasFDerivWithinAt hm
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v) (he.hasFDerivAt (by simp)).fderiv

theorem JointlySmooth.temporal (hf : JointlySmooth f S) (hS : 0 < S)
    (hd : ∀ s ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => f r x) (g s x) (Icc 0 S) s) :
    JointlySmooth g S := by
  have hu : UniqueDiffOn ℝ (Icc 0 S ×ˢ (univ : Set Point)) :=
    (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  unfold JointlySmooth at hf ⊢
  refine ((hf.fderivWithin hu (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ),(0 : Point))))).congr ?_
  rintro ⟨t,x⟩ h
  have hm : MapsTo (fun s : ℝ => (s,x)) (Icc 0 S) (Icc 0 S ×ˢ univ) :=
    fun _ hs => ⟨hs, mem_univ x⟩
  have hh := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have he := ((hf.differentiableOn (by simp)) (t,x) h).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hh.hasDerivWithinAt hm
  have ht := uniqueDiffOn_Icc hS t h.1
  exact ((hd t h.1 x).derivWithin ht).symm.trans (he.derivWithin ht)

namespace Square

private def axis (j : Bool) : Point := if j then (1,0) else (0,1)
private def coord (j : Bool) (k : Mode) : ℝ := if j then k.1 else k.2

private theorem directional {u : Point → ℝ} (hu : SmoothDatum u) (j : Bool) :
    SmoothDatum (fun x => fderiv ℝ u x (axis j)) ∧
    ∀ k, ‖coeff (fun x => fderiv ℝ u x (axis j)) k‖ = |coord j k| * ‖coeff u k‖ := by
  cases j
  · have e : (fun x => fderiv ℝ u x (axis false)) = scalar (dy (coeff u)) := by
      funext x
      simpa only [hu.scalar_coeff, axis, Bool.false_eq_true, ite_false, mul_zero, mul_one, zero_add]
        using hu.toDatum.2.fderiv_scalar x (0,1)
    rw [e, hu.toDatum.dy.coeff_scalar]
    exact ⟨hu.toDatum.dy.toSmoothDatum,fun k => by
      simp [coord, dy, Complex.norm_intCast]⟩
  · have e : (fun x => fderiv ℝ u x (axis true)) = scalar (dx (coeff u)) := by
      funext x
      simpa only [hu.scalar_coeff, axis, ite_true, mul_zero, mul_one, add_zero]
        using hu.toDatum.2.fderiv_scalar x (1,0)
    rw [e, hu.toDatum.dx.coeff_scalar]
    exact ⟨hu.toDatum.dx.toSmoothDatum,fun k => by
      simp [coord, dx, Complex.norm_intCast]⟩

private theorem uniform_direction (hf : JointlySmooth f S) (hS : 0 < S)
    (hd : ∀ t ∈ Icc 0 S, SmoothDatum (f t)) (j : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ k, |coord j k|^m * ‖coeff (f t) k‖ ≤ C := by
  induction m generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod compact_cell).exists_bound_of_continuousOn
      ((ContDiffOn.continuousOn hf).mono (Set.prod_mono Subset.rfl (subset_univ _)))
    refine ⟨max 0 C,le_max_left _ _,fun t ht k => ?_⟩
    rw [pow_zero,one_mul]
    exact norm_coeff_le (fun z hz => (hC (t,z) ⟨ht,hz⟩).trans (le_max_right _ _)) k
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := ih (hf.spatial hS (axis j))
      (fun t ht => (directional (hd t ht) j).1)
    refine ⟨C,hC,fun t ht k => ?_⟩
    rw [pow_succ,mul_assoc,← (directional (hd t ht) j).2 k]
    exact h t ht k

private theorem coordinate_dominance {k : Mode} (hk : k ≠ 0) (m : ℕ) :
    weight m k ≤ 4^m * (|coord true k|^m + |coord false k|^m) := by
  have hr : radius k ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    rw [radius, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    linarith only [show 0 ≤ 2 * |(k.1 : ℝ)| * |(k.2 : ℝ)| by positivity]
  have h0 := add_nonneg zero_le_one (radius_nonneg k)
  simp only [weight, coord, Bool.false_eq_true, ite_false, ite_true]
  rcases le_total |(k.1 : ℝ)| |(k.2 : ℝ)| with h | h
  · have h' : 1 + radius k ≤ 4 * |(k.2 : ℝ)| :=
      by linarith only [one_le_radius hk, hr, h]
    refine (pow_le_pow_left₀ h0 h' m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have h' : 1 + radius k ≤ 4 * |(k.1 : ℝ)| :=
      by linarith only [one_le_radius hk, hr, h]
    refine (pow_le_pow_left₀ h0 h' m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem uniform_weight (hf : JointlySmooth f S) (hS : 0 < S)
    (hd : ∀ t ∈ Icc 0 S, SmoothDatum (f t)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ k, weight m k * ‖coeff (f t) k‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := uniform_direction hf hS hd true m
  obtain ⟨B,hB,hb⟩ := uniform_direction hf hS hd false m
  refine ⟨4^m * (A+B), by positivity, fun t ht k => ?_⟩
  by_cases hz : k = 0
  · rw [hz,(hd t ht).toDatum.1.1,norm_zero,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_right (coordinate_dominance hz m) (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha t ht k) (hb t ht k)) (by positivity)

end Square

theorem JointlySmooth.uniformRapid (hf : JointlySmooth f S) (hS : 0 < S)
    (hd : ∀ t ∈ Icc 0 S, SmoothDatum (f t)) :
    UniformRapid (fun t => coeff (f t)) S := by
  intro m
  obtain ⟨C,_,hb⟩ := Square.uniform_weight hf hS hd (m+4)
  refine ⟨_,summable_inv_weight.mul_right C,fun t ht k => ?_⟩
  apply (le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_weight 4 k))).mpr
  simpa only [weight,add_comm m 4,pow_add,mul_assoc] using hb t ht k

end DSQG
