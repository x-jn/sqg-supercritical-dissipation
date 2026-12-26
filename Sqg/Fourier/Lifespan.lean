/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Bridge
public import Sqg.Fourier.Derivatives
public import Sqg.Local
public import Sqg.GalerkinBounds.Quantitative

/-!
# Smooth periodic Cauchy theory in physical space

All data are real-valued lifts and the solutions satisfy the equation
pointwise on the closed cylinder. The obstruction at a finite maximal
lifespan uses only integrals of classical derivatives of the scalar.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Filter Set Topology

variable {β ν S T : ℝ} {φ : Point → ℝ} {θ ψ : PhysicalPath}

theorem ClassicalSolves.unique (hθ : ClassicalSolves β ν φ θ S) (hb : 0 < β)
    (hu : β ≤ 1) (hn : 0 < ν) (hψ : ClassicalSolves β ν φ ψ S) : EqOn ψ θ (Icc 0 S) := by
  have he := (hθ.toSpectral hb).unique hb hu hn _ (hψ.toSpectral hb)
  intro t ht
  exact (hψ.slice hb ht).scalar_coeff.symm.trans
    ((congrArg scalar (he ht)).trans (hθ.slice hb ht).scalar_coeff)

theorem SmoothDatum.classical_through (hφ : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) {N : ℝ} (hN : 0 < N) (h0 : derivativeEnergy 3 φ ≤ N^2)
    (hS : 0 < S) (ht : S ≤ (36864*N)⁻¹) :
    ∃ θ, ClassicalSolves β ν φ θ S ∧
      ∀ ψ, ClassicalSolves β ν φ ψ S → EqOn ψ θ (Icc 0 S) := by
  have hsob : sob 3 (coeff φ) ≤ (64*N)^2 := by
    calc
      _ ≤ ((4 : ℝ)^3)^2 * derivativeEnergy 3 φ := hφ.sob_le_derivativeEnergy 3
      _ ≤ ((4 : ℝ)^3)^2 * N^2 := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
      _ = _ := by ring
  have hd : S ≤ (576*(64*N))⁻¹ := by rwa [show (576 : ℝ)*(64*N) = 36864*N by ring]
  obtain ⟨θ,hθ⟩ := (hφ.closed_solves_iff hb hu).mpr
    (exists_through_sob_three hn.le hφ.toDatum (by positivity) hsob hS hd)
  exact ⟨θ,hθ,fun _ => hθ.unique hb hu hn⟩

theorem classical_uniform_local (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ φ, SmoothDatum φ → derivativeEnergy 3 φ ≤ M →
      ∃ θ, ClassicalSolves β ν φ θ S ∧
        ∀ ψ, ClassicalSolves β ν φ ψ S → EqOn ψ θ (Icc 0 S) := by
  let N := Real.sqrt (|M|+1)
  have hN : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < (36864*N)⁻¹ := by positivity
  refine ⟨_,hd,fun φ hφ hM => hφ.classical_through hb hu hn hN (hM.trans ?_) hd le_rfl⟩
  rw [show N^2 = |M|+1 from Real.sq_sqrt (by positivity)]
  exact (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)

theorem SmoothDatum.classical_local (hφ : SmoothDatum φ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ S θ, ClassicalSolves β ν φ θ S ∧
      ∀ ψ, ClassicalSolves β ν φ ψ S → EqOn ψ θ (Icc 0 S) := by
  obtain ⟨S,_,hl⟩ := classical_uniform_local hb hu hn (derivativeEnergy 3 φ)
  exact ⟨S,hl _ hφ le_rfl⟩

theorem ClassicalFiniteMaximal.rate (hθ : ClassicalFiniteMaximal β ν φ θ T)
    (hφ : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ((36864 * (T-t))⁻¹)^2 < derivativeEnergy 3 (θ t) := by
  have hs := (hθ.toSpectral hφ hb hu).sob_three_rate hn.le ht
  have hp := sub_pos.mpr ht.2
  have hh : ((576 * (T-t))⁻¹)^2 < sob 3 (coeff (θ t)) :=
    (Real.lt_sqrt (by positivity : (0 : ℝ) ≤ (576 * (T-t))⁻¹)).mp hs
  have hx := hθ.2.1 ((t+T)/2) (by linarith [ht.1,ht.2]) (by linarith [ht.2])
  have h := hx.slice hb (t := t) ⟨ht.1,by linarith [ht.2]⟩
  have he : ((576 * (T-t))⁻¹)^2 =
      ((4 : ℝ)^3)^2 * ((36864 * (T-t))⁻¹)^2 := by field_simp; ring
  rw [he] at hh
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < ((4 : ℝ)^3)^2)).mp
    (hh.trans_le (h.sob_le_derivativeEnergy 3))

theorem ClassicalFiniteMaximal.blowup (hθ : ClassicalFiniteMaximal β ν φ θ T)
    (hφ : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    Tendsto (fun t => derivativeEnergy 3 (θ t)) (𝓝[<] T) atTop := by
  have hd := (hθ.toSpectral hφ hb hu).sob_three_blowup hn.le
  refine tendsto_atTop.mpr (fun b => ?_)
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hθ.1
  filter_upwards [hnear, tendsto_atTop.mp hd (((4 : ℝ)^3)^2 * b)] with t ht hs
  have h := (hθ.2.1 t ht.1 ht.2).slice hb (right_mem_Icc.mpr ht.1.le)
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((4 : ℝ)^3)^2)).mp
    (hs.trans (h.sob_le_derivativeEnergy 3))

theorem SmoothDatum.classical_continuation (hφ : SmoothDatum φ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    (∃ θ, ClassicalGlobal β ν φ θ) ∨ ∃ T θ, ClassicalFiniteMaximal β ν φ θ T ∧
      Tendsto (fun t => derivativeEnergy 3 (θ t)) (𝓝[<] T) atTop := by
  rcases continuation hb hu hn hφ.toDatum with ⟨f,hf⟩ | ⟨T,f,hf,_⟩
  · have h := hf.toClassical hφ.toDatum hb hu
    rw [hφ.scalar_coeff] at h
    exact .inl ⟨_,h⟩
  · have h := hf.toClassical hφ.toDatum hb hu
    rw [hφ.scalar_coeff] at h
    exact .inr ⟨T,_,h,h.blowup hφ hb hu hn⟩

theorem classical_dichotomy (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ClassicalGoalA β ν ↔ ¬ ClassicalGoalB β ν := by
  rw [← goalA_iff_classical hb hu, ← goalB_iff_classical hb hu]
  exact dichotomy hb hu hn

end DSQG
