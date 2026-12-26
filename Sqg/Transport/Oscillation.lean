/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Axis
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A directional modulus estimate for the resolvent

A linear upper bound on the increments is replaced by a parabola that
vanishes at zero. A positive defect would attain its maximum in the
interior. Varying the midpoint transversely and the length longitudinally
then contradicts the elliptic equation.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Topology

variable {a : Field} {i : Bool} {x : Point} {h t m c R : ℝ}

private def capBarrier (m c R h : ℝ) : ℝ := 2*m*h + c*(2*R*h - h^2)

private theorem cap_deriv (m c R h : ℝ) :
    HasDerivAt (capBarrier m c R) (2*m + c*(2*R-2*h)) h := by
  have idh := hasDerivAt_id h
  simpa only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
    (idh.const_mul (2*m)).fun_add (((idh.const_mul (2*R)).fun_sub (idh.fun_pow 2)).const_mul c)

private theorem cap_second (m c R h : ℝ) :
    HasDerivAt (fun z => 2*m + c*(2*R-2*z)) (-2*c) h := by
  have h' := ((((hasDerivAt_id h).const_mul 2).const_sub (2*R)).const_mul c).const_add (2*m)
  convert h' using 1 <;> first | rfl | ring

theorem Rapid.axis_in_square (ha : Rapid a) (i : Bool) (x : Point) (h : ℝ) :
    ∃ y ∈ periodSquare, axisDiff i a y h = axisDiff i a x h := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hp x.1 0
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hp x.2 0
  let v : Point := (2*Real.pi*n, 2*Real.pi*k)
  refine ⟨x+v, ?_, ?_⟩
  · simp only [zsmul_eq_mul, zero_add, mul_comm (n : ℝ), mul_comm (k : ℝ)] at hn hk
    exact ⟨Ico_subset_Icc_self hn, Ico_subset_Icc_self hk⟩
  · have he (z : ℝ) : scalar a (axisShift i (x+v) z) = scalar a (axisShift i x z) := by
      rw [axisShift, add_right_comm]
      exact ha.periodic (axisShift i x z) (n,k)
    rw [axisDiff, axisDiff, he, he]

private theorem Rapid.axis_defect_max (ha : Rapid a) (i : Bool) (hR : 0 < R)
    (t m c : ℝ) :
    ∃ (x : Point) (h : ℝ), h ∈ Icc 0 R ∧ ∀ y z, z ∈ Icc 0 R →
      t * axisDiff i a y z - capBarrier m c R z ≤
        t * axisDiff i a x h - capBarrier m c R h := by
  let F := fun z : Point × ℝ => t * axisDiff i a z.1 z.2 - capBarrier m c R z.2
  have hc : Continuous F := by
    have hsc := ha.differentiable_scalar.continuous
    unfold F axisDiff axisShift capBarrier
    fun_prop
  obtain ⟨⟨x,h⟩, ⟨_,hh⟩, hm⟩ := (periodSquare_compact.prod isCompact_Icc).exists_isMaxOn
    (periodSquare_nonempty.prod (nonempty_Icc.mpr hR.le)) hc.continuousOn
  refine ⟨x,h,hh,fun y z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := ha.axis_in_square i y z
  rw [← hwz]
  exact isMaxOn_iff.mp hm (w,z) ⟨hw,hz⟩

private theorem Rapid.cap_curvature (ha : Rapid a) (t m c : ℝ) (hh : h ∈ Ioo 0 R)
    (hm : ∀ z ∈ Icc 0 R, t * axisDiff i a x z - capBarrier m c R z ≤
      t * axisDiff i a x h - capBarrier m c R h) :
    t * axisDiff i (DSQG.partialField i (DSQG.partialField i a)) x h ≤ -2*c := by
  apply sub_nonpos.mp
  refine second_nonpos_at_contact
    (f := fun z => t * axisDiff i a x z - capBarrier m c R z)
    (g := fun z => t * axisPair i (DSQG.partialField i a) x z - (2*m + c*(2*R-2*z)))
    (h := h) (fun z => ((ha.axis_length i x z).const_mul t).fun_sub (cap_deriv m c R z))
    ((((ha.partialField i).pair_length i x h).const_mul t).fun_sub (cap_second m c R h)) ?_
  exact (isMaxOn_iff.mpr hm).isLocalMax (Icc_mem_nhds hh.1 hh.2)

/-- On increments of half length at most R, a one-sided affine modulus
for the datum gives a parabolic modulus for t(t+Λ²)⁻¹. -/
theorem Rapid.resolvent_increment (ha : Rapid a) (ht : 0 < t) (hc : 0 ≤ c)
    (hR : 0 < R) (hscale : t * R^2 ≤ 1)
    (hinc : ∀ y z, z ∈ Icc 0 R → axisDiff i a y z ≤ 2*m*z + c*R^2)
    (x : Point) (hh : h ∈ Icc 0 R) :
    t * axisDiff i (DSQG.ellRes t a) x h ≤ 2*m*h + c*(2*R*h - h^2) := by
  have hb := ha.ellRes ht
  obtain ⟨y,z,hz,hm⟩ := hb.axis_defect_max i hR t m c
  apply sub_nonpos.mp
  apply (hm x h hh).trans
  have hz0 : 0 ≤ z := hz.1
  have hzR : z ≤ R := hz.2
  have hmid (w : Point) : axisDiff i (DSQG.ellRes t a) w z ≤
      axisDiff i (DSQG.ellRes t a) y z :=
    (mul_le_mul_iff_right₀ ht).mp ((sub_le_sub_iff_right _).mp (hm w z hz))
  have hv := hb.axis_curvature (!i) hmid
  have he := ha.axis_resolvent ht i y z
  have hupper := hinc y z hz
  rcases hz0.eq_or_lt with h0 | h0
  · subst z
    simp [axisDiff, capBarrier]
  rcases hzR.eq_or_lt with h1 | h1
  · have hu := hb.axis_curvature i hmid
    subst z
    unfold capBarrier
    linarith only [hu, hv, he, hupper]
  have hu := hb.cap_curvature t m c (show z ∈ Ioo 0 R from ⟨h0,h1⟩) (hm y)
  have hgeom : t * c * (R-z)^2 ≤ c := by
    have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hzR) (sub_le_self R hz0) 2
    have h2 := (mul_le_mul_of_nonneg_left h1 ht.le).trans hscale
    linarith only [mul_le_mul_of_nonneg_left h2 hc]
  apply nonpos_of_mul_nonpos_right _ ht
  unfold capBarrier
  linarith only [hu, mul_nonpos_of_nonneg_of_nonpos ht.le hv, congrArg (t * ·) he,
    mul_le_mul_of_nonneg_left hupper ht.le, hgeom, hc]

/-- Endpoint slope of the parabolic modulus. The mean of a need not vanish. -/
theorem Rapid.resolvent_partial (ha : Rapid a) (ht : 0 < t) (hc : 0 ≤ c)
    (hR : 0 < R) (hscale : t * R^2 ≤ 1)
    (hinc : ∀ y z, z ∈ Icc 0 R → axisDiff i a y z ≤ 2*m*z + c*R^2) (x : Point) :
    t * scalar (DSQG.ellRes t (DSQG.partialField i a)) x ≤ m + c*R := by
  let g := fun z => t * axisDiff i (DSQG.ellRes t a) x z - capBarrier m c R z
  have hm : IsMaxOn g (Icc 0 R) 0 := by
    refine isMaxOn_iff.mpr fun z hz => ?_
    have he : g 0 = 0 := by simp [g, axisDiff, capBarrier]
    rw [he]
    exact sub_nonpos.mpr (ha.resolvent_increment ht hc hR hscale hinc x hz)
  have hd := (((ha.ellRes ht).axis_length i x 0).const_mul t).fun_sub (cap_deriv m c R 0)
  have hv := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (0 : ℝ) R).segment_subset (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le))
  have hu := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hv
  have h0 : R * (t * (scalar (DSQG.ellRes t (DSQG.partialField i a)) x +
        scalar (DSQG.ellRes t (DSQG.partialField i a)) x) - (2*m + c*(2*R))) ≤ 0 := by
    simpa [axisPair, axisShift, partial_ellRes] using hu
  linarith only [nonpos_of_mul_nonpos_right h0 hR]

end DSQG
