/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetSymmetry
public import Sqg.Profile.SheetBoundary
import Mathlib.Tactic.FinCases

/-!
# Physical Poisson operators on affine data

The stream and fractional derivative below are defined directly by
integrating a harmonic scalar extension in the physical half-space.
A three-dimensional lift only enters the hypotheses on the boundary
data. Uniqueness identifies the operators, including all tail terms.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set MeasureTheory

def flat (t x y : ℝ) : Upper 2 := WithLp.toLp 2 ![t,x,y]

theorem flat_eta (z : Upper 2) : flat (z 0) (z 1) (z 2) = z := by
  ext i
  fin_cases i <;> rfl

theorem flat_mem {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) : flat t x y ∈ upper 2 := ht

theorem planeExtension_flat (V : Upper 3 → ℝ) (t x y : ℝ) :
    planeExtension V (flat t x y) = planeAt V t x y := rfl

def trace (U : Upper 2 → ℝ) (x y : ℝ) : ℝ := U (flat 0 x y)

def potential (U : Upper 2 → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), U (flat t x y)

def physicalKernel (β : ℝ) (U : Upper 2 → ℝ) (x y t : ℝ) : ℝ :=
  (trace U x y - U (flat t x y)) * t^(-(1+β))

def physicalDissipation (β : ℝ) (U : Upper 2 → ℝ) (x y : ℝ) : ℝ :=
  (β / Real.Gamma (1-β)) * ∫ t in Ioi (0 : ℝ), physicalKernel β U x y t

def physicalResidual (β ν c : ℝ) (U : Upper 2 → ℝ) (x y : ℝ) : ℝ :=
  let θ := trace U
  let ψ := potential U
  let θx := deriv (fun r => θ r y) x
  let θy := deriv (θ x) y
  let ψx := deriv (fun r => ψ r y) x
  let ψy := deriv (ψ x) y
  show ℝ from -(c-1)*θ x y + c*(x*θx + y*θy) + (-ψy*θx + ψx*θy) + ν*physicalDissipation β U x y

variable {U : Upper 2 → ℝ} {H V : Upper 3 → ℝ} {β ν : ℝ}

theorem Extension.physical_unique (h : Extension H V) (hr : RadialTrace (boundary V))
    (hu : Physical U) (ht : trace U = plane V) : EqOn U (planeExtension V) (upper 2) := by
  apply hu.unique (h.scalar.physical (h.symmetry hr).2)
  intro z hz
  have he := congrFun (congrFun ht (z 1)) (z 2)
  change U (flat 0 (z 1) (z 2)) = planeExtension V (flat 0 (z 1) (z 2)) at he
  rwa [← hz,flat_eta] at he

theorem Extension.physical_potential (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (he : EqOn U (planeExtension V) (upper 2)) (x y : ℝ) :
    IntegrableOn (fun t => U (flat t x y)) (Ioi 0) ∧ potential U x y = plane H x y := by
  have hfun : EqOn (fun t => U (flat t x y)) (fun t => x*y*V (atHeight t (axis y))) (Ioi 0) :=
    fun _ ht => he (flat_mem (le_of_lt ht) x y)
  obtain ⟨hi,he'⟩ := h.stream_integral hf (axis y)
  refine ⟨(hi.integrable.const_mul (x*y)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht => (hfun ht).symm)),?_⟩
  rw [potential,setIntegral_congr_fun measurableSet_Ioi hfun,integral_const_mul,he']
  rfl

theorem Extension.physical_dissipation (h : Extension H V) (hb : 0 < β) (hu : β < 1)
    (he : EqOn U (planeExtension V) (upper 2)) (x y : ℝ) :
    IntegrableOn (physicalKernel β U x y) (Ioi 0) ∧
      physicalDissipation β U x y = planeDissipation β V x y := by
  have hfun : EqOn (physicalKernel β U x y) (planeKernel β V x y) (Ioi 0) := by
    intro t ht
    simp only [physicalKernel,planeKernel,trace,plane,he (flat_mem le_rfl x y),
      he (flat_mem (le_of_lt ht) x y),planeExtension_flat]
  refine ⟨(h.integrable_plane hb hu x y).integrable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht => (hfun ht).symm)),?_⟩
  rw [physicalDissipation,setIntegral_congr_fun measurableSet_Ioi hfun,planeDissipation]

theorem Extension.physical_residual (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hr : RadialTrace (boundary V)) (hg : Physical U)
    (ht : trace U = plane V) (ν c : ℝ) : physicalResidual β ν c U = planeResidual β ν c H V := by
  have he := h.physical_unique hr hg ht
  have hp : potential U = plane H :=
    funext (fun x => funext (fun y => (h.physical_potential hf he x y).2))
  funext x y
  unfold physicalResidual planeResidual
  rw [ht,hp,(h.physical_dissipation hb hu he x y).2]

end DSQG.Profile.Sheet
