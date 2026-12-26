/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Base
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Angular derivatives of the Fourier transform in logarithmic radius

A local integrable envelope in the radial variable suffices. Angular data
are given on a neighborhood of the closed sector so that the derivatives
at the two boundary rays are ordinary derivatives.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set Filter
open scoped FourierTransform RealInnerProductSpace Topology

/-- Local regularity in the angle with an integrable radial envelope. -/
def AngleAt (W U : Lift) (φ : ℝ) : Prop :=
  ∃ b : RFun, Integrable b ∧ ∀ᶠ θ in 𝓝 φ,
    Integrable (W θ) ∧ Integrable (U θ) ∧
      ∀ t : ℝ, |U θ t| ≤ b t ∧ HasDerivAt (fun y => W y t) (U θ t) θ

/-- The envelope and the angular neighborhood can depend on the angle. -/
def AngleRegular (W U : Lift) : Prop :=
  ∀ φ ∈ Icc (0 : ℝ) (Real.pi / 2), AngleAt W U φ

theorem AngleAt.eventually {W U : Lift} {φ : ℝ} (h : AngleAt W U φ) :
    ∀ᶠ θ in 𝓝 φ, AngleAt W U θ := by
  obtain ⟨b, hb, hloc⟩ := h
  exact hloc.eventually_nhds.mono fun _ hθ => ⟨b, hb, hθ⟩

theorem AngleAt.deriv_ft {W U : Lift} {φ : ℝ} (h : AngleAt W U φ) (ξ : ℝ) :
    HasDerivAt (fun z => ft (W z) ξ) (ft (U φ) ξ) φ := by
  obtain ⟨b, hb, hloc⟩ := h
  let kernel (f : RFun) (t : ℝ) : ℂ := 𝐞 (-⟪t, ξ⟫) • (f t : ℂ)
  have hi (f : RFun) (hf : Integrable f) : Integrable (kernel f) :=
    (Real.fourierIntegral_convergent_iff (f := fun t => (f t : ℂ)) ξ).mpr hf.ofReal
  have h0 := hloc.self_of_nhds
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun θ => kernel (W θ)) (F' := fun θ => kernel (U θ))
    hloc (hloc.mono fun θ hθ => (hi _ hθ.1).aestronglyMeasurable)
    (hi _ h0.1) (hi _ h0.2.1).aestronglyMeasurable ?_ hb ?_).2
  · exact ae_of_all _ fun t θ hθ => by
      simpa only [kernel, Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs] using
        (hθ.2.2 t).1
  · exact ae_of_all _ fun t θ hθ => by
      simpa only [kernel, Circle.smul_def, smul_eq_mul] using
        (hθ.2.2 t).2.ofReal_comp.const_mul (𝐞 (-⟪t, ξ⟫) : ℂ)

theorem angle_deriv {W U : Lift} (h : AngleRegular W U) (ξ φ : ℝ)
    (hφ : φ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (fun z => ft (W z) ξ) (ft (U φ) ξ) φ :=
  (h φ hφ).deriv_ft ξ

theorem angle_twice {W U V : Lift} (h : AngleRegular W U) (h' : AngleRegular U V)
    (ξ φ : ℝ) (hφ : φ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (deriv (fun z => ft (W z) ξ)) (ft (V φ) ξ) φ := by
  exact (angle_deriv h' ξ φ hφ).congr_of_eventuallyEq <|
    (h φ hφ).eventually.mono fun _ hθ => (hθ.deriv_ft ξ).deriv

end DSQG.Fisher
