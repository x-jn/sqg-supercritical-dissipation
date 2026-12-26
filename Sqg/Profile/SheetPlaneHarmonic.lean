/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetPlane
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Harmonicity after the dimension shift

A decaying, axially symmetric harmonic extension U in four dimensions
gives a harmonic extension xy U(t,y,0,0) over the physical plane. The
proof differentiates the rotation identity in the two transverse
directions and includes y = 0. Growth in x is allowed.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology InnerProductSpace Laplacian
open scoped RealInnerProductSpace

def SpatiallyRadial (U : Upper 3 → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → RadialTrace (fun y => U (atHeight t y))

def planeExtension (U : Upper 3 → ℝ) (z : Upper 2) : ℝ :=
  planeAt U (z 0) (z 1) (z 2)

variable {U : Upper 3 → ℝ}

theorem SpatiallyRadial.trace (h : SpatiallyRadial U) : RadialTrace (boundary U) :=
  h 0 le_rfl

private theorem spatial_sq (p : Upper 3) : ‖p‖^2 = (p 0)^2 + ‖ground p‖^2 := by
  simpa only [atHeight_ground] using norm_atHeight_sq (p 0) (ground p)

theorem SpatiallyRadial.eq_of_norm (h : SpatiallyRadial U) {p q : Upper 3}
    (hp : 0 ≤ p 0) (ht : p 0 = q 0) (hn : ‖p‖^2 = ‖q‖^2) : U p = U q := by
  have hh : ‖ground p‖^2 = ‖ground q‖^2 := by
    rw [spatial_sq p,spatial_sq q,ht] at hn
    exact add_left_cancel hn
  have he := le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _))
    (le_of_sq_le_sq hh.ge (norm_nonneg _))
  have h₁ := h (p 0) hp (ground p)
  have h₂ := h (q 0) (ht ▸ hp) (ground q)
  dsimp only at h₁ h₂
  rw [atHeight_ground,ht,he] at h₁
  rw [atHeight_ground] at h₂
  exact h₁.trans h₂.symm

theorem SpatiallyRadial.tangent (h : SpatiallyRadial U) {p w : Upper 3}
    (hp : 0 ≤ p 0) (hw : w 0 = 0) (hd : DifferentiableAt ℝ U p)
    (ho : ⟪p,w⟫ = 0) : fderiv ℝ U p w = 0 := by
  have hne : (fun t : ℝ => U (p+t • w)) = fun t : ℝ => U (p+(-t) • w) := by
    funext t
    exact h.eq_of_norm (by simpa [hw] using hp) (by simp [hw])
      (by simp only [norm_add_sq_real,real_inner_smul_right,ho,mul_zero,add_zero,
        norm_smul,norm_neg])
  have h₀ (e : Upper 3) :
      HasDerivAt (fun t : ℝ => U (p+t • e)) (fderiv ℝ U p e) 0 := by
    have h' : DifferentiableAt ℝ U (p+(0 : ℝ) • e) := by simpa using hd
    simpa only [Function.comp_def,zero_smul,add_zero] using
      h'.hasFDerivAt.comp_hasDerivAt 0 (line_deriv p e 0)
  have hp' := h₀ w
  rw [hne] at hp'
  have hm : HasDerivAt (fun t : ℝ => U (p+(-t) • w)) (-fderiv ℝ U p w) 0 := by
    simpa only [smul_neg,neg_smul,map_neg] using h₀ (-w)
  linarith only [hp'.unique hm]

namespace Shift

abbrev E := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev e := EuclideanSpace.basisFun (Fin 3) ℝ

def liftPoint (z : Upper 2) : Upper 3 := z 0 • E 0 + z 2 • E 1

theorem liftPoint_eq (z : Upper 2) : liftPoint z = atHeight (z 0) (axis (z 2)) := by
  ext i
  fin_cases i <;>
    simp [liftPoint,E,EuclideanSpace.basisFun_apply,PiLp.single_apply,axis,axisVector,atHeight] <;> rfl

@[simp] theorem height_liftPoint (z : Upper 2) : liftPoint z 0 = z 0 := by
  rw [liftPoint_eq,height_atHeight]

theorem smooth_liftPoint : ContDiff ℝ 2 liftPoint :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).smul contDiff_const)

theorem planeExtension_eq (U : Upper 3 → ℝ) (z : Upper 2) :
    planeExtension U z = z 1 * z 2 * U (liftPoint z) := by rw [liftPoint_eq]; rfl

private theorem rotation_deriv (h : SpatiallyRadial U) (hU : Poisson U)
    {z : Upper 2} (hz : z ∈ interiorHalf 2) (j : Fin 4) (hj : j ≠ 0) (hj' : j ≠ 1) (s : ℝ) :
    z 2 * fderiv ℝ U (liftPoint z + s • E j) (E j) =
      s * fderiv ℝ U (liftPoint z + s • E j) (E 1) := by
  let p := liftPoint z + s • E j
  let w := z 2 • E j - s • E 1
  have hp : 0 < p 0 := by
    have hz' : 0 < z 0 := hz
    simpa [p,liftPoint,E,EuclideanSpace.basisFun_apply,PiLp.single_apply,hj,Ne.symm hj] using hz'
  have hw : w 0 = 0 := by
    simp [w,E,EuclideanSpace.basisFun_apply,Ne.symm hj]
  have ho : ⟪p,w⟫ = 0 := by
    simp [w,inner_sub_right,real_inner_smul_right,p,liftPoint,E,
      EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right,
      hj,hj',Ne.symm hj']
    ring
  have hd := h.tangent hp.le hw ((hU.harmonic p hp).1.differentiableAt (by norm_num)) ho
  unfold w at hd
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd
  exact sub_eq_zero.mp hd

private theorem transverse (h : SpatiallyRadial U) (hU : Poisson U)
    {z : Upper 2} (hz : z ∈ interiorHalf 2) (j : Fin 4) (hj : j ≠ 0) (hj' : j ≠ 1) :
    z 2 * iteratedFDeriv ℝ 2 U (liftPoint z) ![E j,E j] =
      fderiv ℝ U (liftPoint z) (E 1) := by
  let p := liftPoint z
  have hp : p ∈ interiorHalf 3 := by simpa only [p,interiorHalf,mem_ofPred,height_liftPoint] using hz
  have hc := (hU.harmonic p hp).1
  let g := fun s : ℝ => fderiv ℝ U (p+s • E j) (E 1)
  have hg : DifferentiableAt ℝ g 0 := by
    have he : DifferentiableAt ℝ (fderiv ℝ U) (p+(0 : ℝ) • E j) := by
      rw [zero_smul,add_zero]
      exact (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (he.comp 0 (line_deriv p (E j) 0).differentiableAt).clm_apply (differentiableAt_const (E 1))
  have hd := (second_line hc (E j)).const_mul (z 2)
  have he : (fun s : ℝ => z 2 * fderiv ℝ U (p+s • E j) (E j)) =
      fun s : ℝ => s * g s := funext (rotation_deriv h hU hz j hj hj')
  rw [he] at hd
  simpa only [g,one_mul,zero_mul,add_zero,zero_smul] using
    hd.unique ((hasDerivAt_id' (0 : ℝ)).mul hg.hasDerivAt)

private theorem sheet_smooth (hU : Poisson U) {z : Upper 2} (hz : z ∈ interiorHalf 2) :
    ContDiffAt ℝ 2 (planeExtension U) z := by
  have hp : liftPoint z ∈ interiorHalf 3 := by
    simpa only [interiorHalf,mem_ofPred,height_liftPoint] using hz
  simp_rw [show planeExtension U = fun w => w 1 * w 2 * U (liftPoint w) from
    funext (planeExtension_eq U)]
  have h1 : ContDiff ℝ 2 (fun w : Upper 2 => w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun w : Upper 2 => w 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h1.contDiffAt.mul h2.contDiffAt).mul
    ((hU.harmonic _ hp).1.comp z smooth_liftPoint.contDiffAt)

private theorem along_t (z : Upper 2) (s : ℝ) :
    planeExtension U (z+s • e 0) = z 1 * z 2 * U (liftPoint z+s • E 0) := by
  rw [planeExtension_eq]
  have h0 : (z+s • e 0) 0 = z 0 + s := by
    simp [e,EuclideanSpace.basisFun_apply]
  have h1 : (z+s • e 0) 1 = z 1 := by
    simp [e,EuclideanSpace.basisFun_apply]
  have h2 : (z+s • e 0) 2 = z 2 := by
    simp [e,EuclideanSpace.basisFun_apply]
  rw [liftPoint,h0,h1,h2,add_smul,add_right_comm,liftPoint]

private theorem along_x (z : Upper 2) (s : ℝ) :
    planeExtension U (z+s • e 1) = (z 1 + s) * z 2 * U (liftPoint z) := by
  simp [planeExtension_eq,liftPoint,e,EuclideanSpace.basisFun_apply]

private theorem along_y (z : Upper 2) (s : ℝ) :
    planeExtension U (z+s • e 2) = z 1 * (z 2 + s) * U (liftPoint z+s • E 1) := by
  rw [planeExtension_eq]
  have h0 : (z+s • e 2) 0 = z 0 := by
    simp [e,EuclideanSpace.basisFun_apply]
  have h1 : (z+s • e 2) 1 = z 1 := by
    simp [e,EuclideanSpace.basisFun_apply]
  have h2 : (z+s • e 2) 2 = z 2 + s := by
    simp [e,EuclideanSpace.basisFun_apply]
  rw [liftPoint,h0,h1,h2,add_smul,← add_assoc,liftPoint]

private theorem second_t (hU : Poisson U) {z : Upper 2} (hz : z ∈ interiorHalf 2) :
    iteratedFDeriv ℝ 2 (planeExtension U) z ![e 0,e 0] =
      z 1 * z 2 * iteratedFDeriv ℝ 2 U (liftPoint z) ![E 0,E 0] := by
  have hp : liftPoint z ∈ interiorHalf 3 := by
    simpa only [interiorHalf,mem_ofPred,height_liftPoint] using hz
  have h := (hU.harmonic _ hp).1
  refine hessian_of_line (sheet_smooth hU hz) (e 0) ?_ ((second_line h (E 0)).const_mul (z 1*z 2))
  rw [funext (along_t (U := U) z)]
  exact (first_line h (E 0)).mono (fun _ hh => hh.const_mul (z 1*z 2))

private theorem second_x (hU : Poisson U) {z : Upper 2} (hz : z ∈ interiorHalf 2) :
    iteratedFDeriv ℝ 2 (planeExtension U) z ![e 1,e 1] = 0 := by
  refine hessian_of_line (sheet_smooth hU hz) (e 1) ?_
    (hasDerivAt_const (𝕜 := ℝ) (0 : ℝ) (z 2 * U (liftPoint z)))
  rw [funext (along_x (U := U) z)]
  refine Eventually.of_forall (fun t => ?_)
  simpa only [one_mul] using
    (((hasDerivAt_id' t).const_add (z 1)).mul_const (z 2)).mul_const (U (liftPoint z))

private theorem second_y (hU : Poisson U) {z : Upper 2} (hz : z ∈ interiorHalf 2) :
    iteratedFDeriv ℝ 2 (planeExtension U) z ![e 2,e 2] =
      z 1 * (2 * fderiv ℝ U (liftPoint z) (E 1) +
        z 2 * iteratedFDeriv ℝ 2 U (liftPoint z) ![E 1,E 1]) := by
  have hp : liftPoint z ∈ interiorHalf 3 := by
    simpa only [interiorHalf,mem_ofPred,height_liftPoint] using hz
  have h := (hU.harmonic _ hp).1
  let g := fun t : ℝ => z 1 * U (liftPoint z+t • E 1) +
    z 1 * (z 2+t) * fderiv ℝ U (liftPoint z+t • E 1) (E 1)
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => z 1 * (z 2+s)) (z 1) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_add (z 2)).const_mul (z 1)
  refine hessian_of_line (sheet_smooth hU hz) (e 2) (g := g) ?_ ?_
  · rw [funext (along_y (U := U) z)]
    exact (first_line h (E 1)).mono (fun t hh => (hl t).mul hh)
  · have hd := (first_line h (E 1)).self_of_nhds
    convert (hd.const_mul (z 1)).add ((hl 0).mul (second_line h (E 1))) using 1
    simp only [zero_smul,add_zero]
    ring

private theorem laplace (h : SpatiallyRadial U) (hU : Poisson U) {z : Upper 2}
    (hz : z ∈ interiorHalf 2) : Δ (planeExtension U) z = 0 := by
  have hp : liftPoint z ∈ interiorHalf 3 := by
    simpa only [interiorHalf,mem_ofPred,height_liftPoint] using hz
  have hu : Δ U (liftPoint z) = 0 := (hU.harmonic _ hp).2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis U E,Fin.sum_univ_four] at hu
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (planeExtension U) e,Fin.sum_univ_three,
    second_t hU hz,second_x hU hz,second_y hU hz]
  have h2 := transverse h hU hz 2 (by decide) (by decide)
  have h3 := transverse h hU hz 3 (by decide) (by decide)
  linear_combination z 1 * z 2 * hu - z 1 * h2 - z 1 * h3

theorem harmonic (h : SpatiallyRadial U) (hU : Poisson U) :
    HarmonicOnNhd (planeExtension U) (interiorHalf 2) := by
  intro z hz
  refine ⟨sheet_smooth hU hz,?_⟩
  filter_upwards [interiorHalf_open.mem_nhds hz] with w hw
  exact laplace h hU hw

theorem continuous (hU : Poisson U) : ContinuousOn (planeExtension U) (upper 2) := by
  rw [show planeExtension U = fun z => z 1 * z 2 * U (liftPoint z) from
    funext (planeExtension_eq U)]
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h₂ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  exact (h₁.mul h₂).continuousOn.mul
    (hU.continuous.comp smooth_liftPoint.continuous.continuousOn
      (fun z hz => by simpa only [upper,mem_ofPred,height_liftPoint] using hz))

end Shift
end DSQG.Profile.Sheet
