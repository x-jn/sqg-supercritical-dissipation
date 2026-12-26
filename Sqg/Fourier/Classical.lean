/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Uniform
public import Sqg.Transport.PDE
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From the physical equation to the mode equations

Only the initial mean is required to vanish. The equation gives conservation
of the mean because both the Riesz velocity and positive-order dissipation
kill constants. Joint smoothness on the closed cylinder supplies the time
regularity and the uniform spatial decay needed for the spectral formulation.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set
open scoped ContDiff

/-- The unforced right hand side in physical variables. -/
def physicalRhs (β ν : ℝ) (u : Point → ℝ) (x : Point) : ℝ :=
  -(fderiv ℝ u x (flow (coeff u) x)) - ν * scalar (diss β (coeff u)) x

/-- The scalar is a smooth periodic lift. The velocity and fractional
dissipation are prescribed by Fourier multipliers, with no presumed mode ODE. -/
structure ClassicalSolves (β ν : ℝ) (φ : Point → ℝ) (θ : PhysicalPath) (S : ℝ) : Prop where
  pos : 0 < S
  initial : θ 0 = φ
  mean_zero : cellMean φ = 0
  smooth : JointlySmooth θ S
  periodic : ∀ t ∈ Icc 0 S, TorusPeriodic (θ t)
  equation : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => θ s x)
    (physicalRhs β ν (θ t) x) (Icc 0 S) t

variable {β ν S t : ℝ} {φ : Point → ℝ} {θ : PhysicalPath}

theorem SmoothDatum.coeff_rhs (h : SmoothDatum φ) (hb : 0 < β) (ν : ℝ) :
    coeff (physicalRhs β ν φ) = rhs β ν (coeff φ) := by
  have ha := h.toDatum
  have hs (x : Point) : HasSum (fun k => rhs β ν (coeff φ) k * phase k x)
      ((physicalRhs β ν φ x : ℝ) : ℂ) := by
    have hd := ((ha.2.diss hb.le).hasSum_synth x).mul_left (ν : ℂ)
    have hx := (hasSum_adv ha ha x).sub hd
    have hval : fderiv ℝ φ x (flow (coeff φ) x) =
        scalar (DSQG.dx (coeff φ)) x * scalar (velX (coeff φ)) x +
        scalar (DSQG.dy (coeff φ)) x * scalar (velY (coeff φ)) x := by
      simpa only [h.scalar_coeff, flow] using ha.2.fderiv_scalar x (flow (coeff φ) x)
    rw [ha.velX.synth_eq,ha.velY.synth_eq,ha.dx.synth_eq,ha.dy.synth_eq,
      (ha.diss hb.le).synth_eq] at hx
    rw [physicalRhs,hval,mul_comm (scalar (DSQG.dx (coeff φ)) x),
      mul_comm (scalar (DSQG.dy (coeff φ)) x), Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    refine hx.congr_fun (fun k => ?_)
    simp only [rhs, decayRate, diss, Complex.ofReal_mul]
    ring
  have hsum : Summable (fun k => ‖rhs β ν (coeff φ) k‖) := by
    simpa only [norm_mul,norm_phase,mul_one] using (hs 0).summable.norm
  have hfun : (fun x => (physicalRhs β ν φ x : ℂ)) = synth (rhs β ν (coeff φ)) :=
    funext fun x => (hs x).tsum_eq.symm
  rw [coeff,hfun,cCoeff_synth_of_summable hsum]

namespace Square

local instance : Fact (0 < torusPeriod) := ⟨torusPeriod_pos⟩

theorem fc_const (c : ℂ) (n : ℤ) :
    fc (fun _ => c) n = if n = 0 then c else 0 := by
  have he := congrFun (fc_lift (fun _ => c)) n
  rw [AddCircle.fourierCoeff_const,Pi.single_apply] at he
  simpa only [eq_comm] using he

theorem coeff_const (c : ℝ) (k : Mode) :
    coeff (fun _ => c) k = if k = 0 then (c : ℂ) else 0 := by
  rcases k with ⟨p,q⟩
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [coeff,cCoeff,fc_const, hp,hq, Prod.ext_iff]

def centered (u : Point → ℝ) : Point → ℝ := fun x => u x - cellMean u

theorem centered_coeff (hf : Continuous φ) (k : Mode) :
    coeff (centered φ) k = if k = 0 then 0 else coeff φ k := by
  unfold centered
  rw [coeff_sub hf continuous_const, coeff_const]
  by_cases hk : k = 0 <;> simp [hk,coeff_zero]

theorem centered_datum (hs : ContDiff ℝ ∞ φ) (hp : TorusPeriodic φ) :
    SmoothDatum (centered φ) := by
  refine ⟨hs.sub contDiff_const, fun x k => ?_, ?_⟩
  · simp only [centered,hp x k]
  apply Complex.ofReal_injective
  rw [← coeff_zero, centered_coeff hs.continuous, ite_eq_left rfl, Complex.ofReal_zero]

theorem physicalRhs_centered (hf : Continuous φ) (hb : 0 < β) (ν : ℝ) :
    physicalRhs β ν (centered φ) = physicalRhs β ν φ := by
  have hp : potential (coeff (centered φ)) = potential (coeff φ) := by
    funext k
    by_cases hk : k = 0 <;> simp [potential,centered_coeff hf,hk]
  have hd : diss β (coeff (centered φ)) = diss β (coeff φ) := by
    funext k
    by_cases hk : k = 0 <;> simp [diss,centered_coeff hf,hk, Real.zero_rpow hb.ne']
  funext x
  simp only [physicalRhs,hd,flow,velX,velY,hp]
  rw [show fderiv ℝ (centered φ) x = fderiv ℝ φ x from fderiv_sub_const (cellMean φ)]

theorem rhs_zero (hb : 0 < β) (ν : ℝ) (a : Field) : rhs β ν a 0 = 0 := by
  have he (p : Mode) : interaction a a 0 p = 0 := by
    have hw : wedge p (0-p) = 0 := by
      simp only [wedge,zero_sub,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
      ring
    rw [interaction,coupling,hw]
    simp
  simp [rhs,adv,he,decayRate,Real.zero_rpow hb.ne']

end Square

theorem ClassicalSolves.coeff_deriv (h : ClassicalSolves β ν φ θ S)
    (ht : t ∈ Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun s => coeff (θ s) k) (coeff (physicalRhs β ν (θ t)) k) (Icc 0 S) t :=
  hasDerivWithinAt_coeff (fun _ hs => (h.smooth.at_time hs).continuous)
    (ContDiffOn.continuousOn
      (h.smooth.temporal (g := fun s => physicalRhs β ν (θ s)) h.pos h.equation))
    h.equation ht k

theorem ClassicalSolves.mean_at (h : ClassicalSolves β ν φ θ S) (hb : 0 < β)
    (ht : t ∈ Icc 0 S) : cellMean (θ t) = 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => coeff (θ r) 0) 0 (Icc 0 S) s := by
    have hφ := h.smooth.at_time hs
    have hc := Square.centered_datum hφ (h.periodic s hs)
    have hx := h.coeff_deriv hs 0
    rw [← Square.physicalRhs_centered hφ.continuous hb ν, hc.coeff_rhs hb ν,
      Square.rhs_zero hb] at hx
    exact hx
  have hh := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => coeff (θ r) 0) (f' := fun _ => 0) hd
    (fun _ _ => (norm_zero : ‖(0 : ℂ)‖ = 0).le) (left_mem_Icc.mpr h.pos.le) ht
  simp only [h.initial,coeff_zero,h.mean_zero,Complex.ofReal_zero,sub_zero,zero_mul] at hh
  exact Complex.ofReal_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem ClassicalSolves.slice (h : ClassicalSolves β ν φ θ S) (hb : 0 < β)
    (ht : t ∈ Icc 0 S) : SmoothDatum (θ t) :=
  ⟨h.smooth.at_time ht,h.periodic _ ht,h.mean_at hb ht⟩

theorem ClassicalSolves.toSpectral (h : ClassicalSolves β ν φ θ S) (hb : 0 < β) :
    Solves β ν (coeff φ) (fun s => coeff (θ s)) S where
  pos := h.pos
  initial := congrArg coeff h.initial
  reality _ ht := (h.slice hb ht).toDatum.1
  rapid := h.smooth.uniformRapid h.pos (fun _ ht => h.slice hb ht)
  equation t ht k := by
    have hx := h.coeff_deriv ht k
    have hφ := h.slice hb ht
    rw [hφ.coeff_rhs hb ν] at hx
    exact ⟨_,(hφ.toDatum.2.summable_interaction hφ.toDatum.2 k).hasSum,hx⟩

end DSQG
