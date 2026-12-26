/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Bridge
public import Sqg.Scaling

/-!
# Positive viscosity changes in physical space

There is no spatial dilation. Multiplying both the amplitude and the
clock rate by c multiplies the viscosity by c and divides the exact
maximal time by c.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set
variable {β ν S T c : ℝ} {φ : Point → ℝ} {θ ψ : PhysicalPath}

def scalePath (c : ℝ) (θ : PhysicalPath) : PhysicalPath :=
  fun t x => c * θ (c*t) x

theorem scalar_scaleField (c : ℝ) (a : Field) :
    scalar (scaleField c a) = fun x => c * scalar a x := by
  funext x
  simp only [scalar,synth,scaleField,mul_assoc,tsum_mul_left,Complex.re_ofReal_mul]

theorem ClassicalSolves.of_eqOn (hθ : ClassicalSolves β ν φ θ S)
    (hp : EqOn ψ θ (Icc 0 S)) : ClassicalSolves β ν φ ψ S where
  pos := hθ.pos
  initial := (hp ⟨le_rfl,hθ.pos.le⟩).trans hθ.initial
  mean_zero := hθ.mean_zero
  smooth := ContDiffOn.congr hθ.smooth (fun z hz => congrFun (hp hz.1) z.2)
  periodic _ ht := by rw [hp ht]; exact hθ.periodic _ ht
  equation t ht x := by
    rw [hp ht]
    exact (hθ.equation t ht x).congr_of_mem (fun _ hs => congrFun (hp hs) x) ht

theorem ClassicalSolves.scale (hθ : ClassicalSolves β ν φ θ S)
    (hb : 0 < β) (hu : β ≤ 1) (hc : 0 < c) :
    ClassicalSolves β (c*ν) (fun x => c * φ x) (scalePath c θ) (S/c) := by
  have hφ : SmoothDatum φ := by
    rw [← hθ.initial]
    exact hθ.slice hb (left_mem_Icc.mpr hθ.pos.le)
  have h := ((hθ.toSpectral hb).scale hc).toClassical hb hu
  rw [scalar_scaleField,hφ.scalar_coeff] at h
  apply h.of_eqOn
  intro t ht
  have hs : c*t ∈ Icc 0 S := ⟨mul_nonneg hc.le ht.1,(le_div_iff₀' hc).mp ht.2⟩
  simp only [scaleHistory,scalar_scaleField,(hθ.slice hb hs).scalar_coeff]
  rfl

private theorem undo_scale (hψ : ClassicalSolves β (c*ν) (fun x => c * φ x) ψ S)
    (hb : 0 < β) (hu : β ≤ 1) (hc : 0 < c) :
    ClassicalSolves β ν φ (scalePath c⁻¹ ψ) (c*S) := by
  simpa only [inv_mul_cancel_left₀ hc.ne',div_inv_eq_mul,mul_comm S c] using
    hψ.scale hb hu (inv_pos.mpr hc)

private theorem eq_scaled (hc : 0 < c)
    (h : EqOn (scalePath c⁻¹ ψ) θ (Icc 0 (c*S))) : EqOn ψ (scalePath c θ) (Icc 0 S) := by
  intro t ht
  have hs : c*t ∈ Icc 0 (c*S) :=
    ⟨mul_nonneg hc.le ht.1,mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  funext x
  simpa only [scalePath,inv_mul_cancel_left₀ hc.ne',mul_inv_cancel_left₀ hc.ne'] using
    congrArg (fun y => c*y) (congrFun (h hs) x)

theorem ClassicalFiniteMaximal.scale (hθ : ClassicalFiniteMaximal β ν φ θ T)
    (hb : 0 < β) (hu : β ≤ 1) (hc : 0 < c) :
    ClassicalFiniteMaximal β (c*ν) (fun x => c * φ x) (scalePath c θ) (T/c) := by
  refine ⟨div_pos hθ.1 hc,?_,?_⟩
  · intro s hs hst
    have hf := hθ.2.1 (c*s) (mul_pos hc hs) ((lt_div_iff₀' hc).mp hst)
    simpa only [mul_div_cancel_left₀ s hc.ne'] using hf.scale hb hu hc
  · intro s ψ hψ
    obtain ⟨hlt,he⟩ := hθ.2.2 _ _ (undo_scale hψ hb hu hc)
    exact ⟨(lt_div_iff₀' hc).mpr hlt,eq_scaled hc he⟩

theorem ClassicalGlobal.scale (hθ : ClassicalGlobal β ν φ θ)
    (hb : 0 < β) (hu : β ≤ 1) (hc : 0 < c) :
    ClassicalGlobal β (c*ν) (fun x => c * φ x) (scalePath c θ) := by
  intro s hs
  obtain ⟨hf,hf'⟩ := hθ (c*s) (mul_pos hc hs)
  refine ⟨?_,fun ψ hψ => eq_scaled hc (hf' _ (undo_scale hψ hb hu hc))⟩
  simpa only [mul_div_cancel_left₀ s hc.ne'] using hf.scale hb hu hc

end DSQG
