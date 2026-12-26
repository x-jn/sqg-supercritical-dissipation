/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetPlaneHarmonic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Rotation invariance of the extension

Only the scalar trace has to be radial. Reflections preserving the height
leave the Poisson system invariant. Uniqueness gives the radiality of
both extensions, including the stream on the boundary.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology InnerProductSpace Laplacian Submodule
open scoped RealInnerProductSpace

variable {n : ℕ} {H V : Upper n → ℝ}

private theorem hessian_comp (e : Upper n ≃ₗᵢ[ℝ] Upper n) {z : Upper n}
    (h : ContDiffAt ℝ 2 V (e z)) (p : Upper n) :
    iteratedFDeriv ℝ 2 (V ∘ e) z ![p,p] =
      iteratedFDeriv ℝ 2 V (e z) ![e p,e p] := by
  refine hessian_of_line (h.comp z e.contDiff.contDiffAt) p ?_ (second_line h (e p))
  have he : (fun t : ℝ => (V ∘ e) (z+t • p)) = fun t : ℝ => V (e z+t • e p) := by
    simp only [Function.comp_apply,map_add,map_smul]
  rw [he]
  exact first_line h (e p)

private theorem laplace_comp (e : Upper n ≃ₗᵢ[ℝ] Upper n) {z : Upper n}
    (h : ContDiffAt ℝ 2 V (e z)) : Δ (V ∘ e) z = Δ V (e z) := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (V ∘ e) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis V (b.map e)]
  exact Finset.sum_congr rfl (fun i _ => hessian_comp e h (b i))

abbrev vertical (n : ℕ) : Upper n := EuclideanSpace.single 0 1

private theorem vertical_coord {e : Upper n ≃ₗᵢ[ℝ] Upper n}
    (he : e (vertical n) = vertical n) (z : Upper n) : e z 0 = z 0 := by
  have hi := e.inner_map_map (vertical n) z
  rw [he] at hi
  simpa [vertical,EuclideanSpace.inner_single_left] using hi

theorem Poisson.compose {e : Upper n ≃ₗᵢ[ℝ] Upper n} (h : Poisson V)
    (he : e (vertical n) = vertical n) : Poisson (V ∘ e) where
  continuous := h.continuous.comp e.continuous.continuousOn
    (fun z hz => by simpa only [upper,mem_ofPred,vertical_coord he] using hz)
  harmonic z hz := by
    have hm (x : Upper n) (hx : x ∈ interiorHalf n) : e x ∈ interiorHalf n := by
      simpa only [interiorHalf,mem_ofPred,vertical_coord he] using hx
    refine ⟨(h.harmonic _ (hm _ hz)).1.comp z e.contDiff.contDiffAt,?_⟩
    filter_upwards [interiorHalf_open.mem_nhds hz] with x hx
    have h₁ := h.harmonic _ (hm _ hx)
    exact (laplace_comp e h₁.1).trans h₁.2.eq_of_nhds
  decay δ hδ := by
    obtain ⟨R,hR,hb⟩ := h.decay δ hδ
    refine ⟨R,hR,fun z hz hRz => hb (e z) ?_ ?_⟩
    · simpa only [upper,mem_ofPred,vertical_coord he] using hz
    · rwa [e.norm_map]

private theorem height_affine (t : ℝ) (y : Space n) :
    atHeight t y = t • vertical n + atHeight 0 y := by
  ext i
  cases i using Fin.cases <;> simp [vertical]

private theorem image_height {e : Upper n ≃ₗᵢ[ℝ] Upper n} (he : e (vertical n) = vertical n)
    (t : ℝ) (y : Space n) :
    e (atHeight t y) = atHeight t (ground (e (atHeight 0 y))) := by
  have h₀ : atHeight 0 (ground (e (atHeight 0 y))) = e (atHeight 0 y) := by
    simpa only [vertical_coord he,height_atHeight] using atHeight_ground (e (atHeight 0 y))
  rw [height_affine t y,map_add,map_smul,he,
    height_affine t (ground (e (atHeight 0 y))),h₀]

theorem Extension.compose {e : Upper n ≃ₗᵢ[ℝ] Upper n} (h : Extension H V)
    (he : e (vertical n) = vertical n) : Extension (H ∘ e) (V ∘ e) where
  stream := h.stream.compose he
  scalar := h.scalar.compose he
  normal y t ht := by
    have hfun : (fun s => (H ∘ e) (atHeight s y)) =
        fun s => H (atHeight s (ground (e (atHeight 0 y)))) :=
      funext (fun s => congrArg H (image_height he s y))
    rw [hfun,Function.comp_apply,image_height he t y]
    exact h.normal _ _ ht
  traceDeriv y := by
    have hfun : (fun s => (V ∘ e) (atHeight s y)) =
        fun s => V (atHeight s (ground (e (atHeight 0 y)))) :=
      funext (fun s => congrArg V (image_height he s y))
    rw [hfun]
    exact h.traceDeriv _

theorem Extension.symmetry {H V : Upper 3 → ℝ} (h : Extension H V)
    (hr : RadialTrace (boundary V)) : SpatiallyRadial H ∧ SpatiallyRadial V := by
  have hrot (p q : Upper 3) (hp : p ∈ upper 3) (ht : p 0 = q 0) (hn : ‖p‖ = ‖q‖) :
      H p = H q ∧ V p = V q := by
    let e := (ℝ ∙ (p-q))ᗮ.reflection
    have he : e (vertical 3) = vertical 3 := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [vertical,EuclideanSpace.inner_single_left,ht]
    have heq : e p = q := Submodule.reflection_sub hn
    have htrace : boundary (V ∘ e) = boundary V := by
      funext y
      have hz := congrArg norm (image_height he 0 y)
      rw [e.norm_map,norm_atHeight_zero,norm_atHeight_zero] at hz
      change V (e (atHeight 0 y)) = boundary V y
      rw [image_height he]
      exact (hr _).trans (by rw [← hz,← hr y])
    obtain ⟨h₁,h₂⟩ := h.unique (h.compose he) htrace.symm
    simpa only [Function.comp_apply,heq] using And.intro (h₁ hp) (h₂ hp)
  have hh (t : ℝ) (ht : 0 ≤ t) (y : Space 3) :
      H (atHeight t y) = H (atHeight t (axis ‖y‖)) ∧
      V (atHeight t y) = V (atHeight t (axis ‖y‖)) := by
    apply hrot _ _ (atHeight_mem ht y) (by simp)
    have he : ‖atHeight t y‖^2 = ‖atHeight t (axis ‖y‖)‖^2 := by
      simp [norm_atHeight_sq]
    exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
      (le_of_sq_le_sq he.ge (norm_nonneg _))
  exact ⟨fun t ht y => (hh t ht y).1,fun t ht y => (hh t ht y).2⟩

end DSQG.Profile.Sheet
