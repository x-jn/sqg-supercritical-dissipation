/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Basin
public import Sqg.Synthesis.Joint
public import Sqg.Synthesis.PhysicalBounds
public import Sqg.Transport.PDE

/-!
# The bottom-shell bound in physical variables

The uniform first Fourier moment gives explicit bounds on both derivatives
with respect to the maximum norm on the two spatial coordinates.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set
open scoped ContDiff

variable {β ν N A : ℝ} {a : Field}

/-- Global existence in the stated basin, with joint smoothness, the
pointwise physical equation and uniform spatial bounds on the same solution. -/
theorem global_physical_of_basin (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Datum a) (hi : InBasin β ν N A a) :
    ∃ f, Global β ν a f ∧
      (∀ S : ℝ, 0 < S →
        ContDiffOn ℝ ∞ (fun z : ℝ × Point => scalar (f z.1) z.2) (Icc 0 S ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × Point => flow (f z.1) z.2) (Icc 0 S ×ˢ univ) ∧
        ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => scalar (f s) x)
          (-(fderiv ℝ (scalar (f t)) x (flow (f t) x)) -
            ν * scalar (diss β (f t)) x) (Icc 0 S) t) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x,
        |scalar (f t) x| ≤ 32896 * A ∧ ‖flow (f t) x‖ ≤ 32896 * A ∧
        ‖fderiv ℝ (scalar (f t)) x‖ ≤ 65792 * A ∧
        ‖fderiv ℝ (flow (f t)) x‖ ≤ 65792 * A := by
  obtain ⟨f, hf, hs⟩ := global_of_basin hb hu hn ha hi
  refine ⟨f, hf, fun S hS => ?_, fun t ht x => ?_⟩
  · have h := (hf S hS).1
    exact ⟨h.scalar_smooth hb hu, h.flow_smooth hb hu, fun _ h₁ => h.transport hb hu h₁⟩
  · have h := (hf (t + 1) (by linarith)).1
    have ht' : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have htD := h.datum_at ht'
    obtain ⟨hN, hA, _, hm, he, _⟩ := hi
    have hm' := (h.mass_le hb hu hn ht').trans hm
    have he' := (mul_le_mul_of_nonneg_left (h.excess_le hb hu hn ht')
      (show 0 ≤ N^4 from by positivity)).trans he
    have hmom := Basin.gradient htD.2 hN hA hm' he' (hs t ht)
    have hx := htD.physical_bounds hmom x
    rwa [show (2 : ℝ) * (32896 * A) = 65792 * A by ring] at hx

end DSQG
