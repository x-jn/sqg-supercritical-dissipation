/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Jets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# First variation of the radial Fisher information under a Poisson difference

We differentiate in the logarithmic radius at fixed height and justify the
integral exchange by absolute integrability. The comparison of the densities
at two heights is the supporting plane inequality for a quadratic perspective.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set Filter Topology

/-- Absolute convergence and local domination in logarithmic radius. -/
structure HeatRegular (β : ℝ) (V : Lift) : Prop where
  pos (z t : ℝ) (hz : 0 ≤ z) : 0 < V z t
  diff (z : ℝ) (hz : 0 ≤ z) : Differentiable ℝ (V z)
  int (t : ℝ) : IntegrableOn (fun z => jump β V z t) (Ioi (0 : ℝ))
  meas (t : ℝ) : AEStronglyMeasurable (fun z => deriv (jump β V z) t)
    (volume.restrict (Ioi (0 : ℝ)))
  dom (t : ℝ) : ∃ (s : Set ℝ) (b : RFun), s ∈ 𝓝 t ∧ IntegrableOn b (Ioi 0) ∧
    ∀ z > 0, ∀ u ∈ s, ‖deriv (jump β V z) u‖ ≤ b z
  prod : Integrable (Function.uncurry (fun z => lin (V 0) (jump β V z)))
    ((volume.restrict (Ioi (0 : ℝ))).prod volume)

variable {β : ℝ} {V : Lift}

theorem lin_self {f : RFun} {t : ℝ} (hp : 0 < f t) : lin f f t = den f t := by
  unfold lin den
  field_simp
  ring

theorem lin_le_den (f : RFun) {h : RFun} {t : ℝ} (hp : 0 < h t) : lin f h t ≤ den h t := by
  rw [lin, den, le_div_iff₀ hp]
  nlinarith only [sq_nonneg (deriv h t - deriv f t / f t * h t)]

theorem HeatRegular.jump_deriv (hk : HeatRegular β V) {z : ℝ} (hz : 0 < z) (t : ℝ) :
    HasDerivAt (jump β V z)
      ((deriv (V 0) t - deriv (V z) t) * z ^ (-(1 + β))) t :=
  (((hk.diff 0 le_rfl t).hasDerivAt.sub (hk.diff z hz.le t).hasDerivAt).mul_const _)

theorem HeatRegular.diffusion_deriv (hk : HeatRegular β V) (t : ℝ) :
    IntegrableOn (fun z => deriv (jump β V z) t) (Ioi (0 : ℝ)) ∧
      HasDerivAt (diffusion β V)
        (β / Real.Gamma (1-β) * ∫ z in Ioi (0 : ℝ), deriv (jump β V z) t) t := by
  obtain ⟨s, b, hs, hi, hdom⟩ := hk.dom t
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => jump β V z u) (F' := fun u z => deriv (jump β V z) u)
    (μ := volume.restrict (Ioi (0 : ℝ))) (bound := b) hs
    (Eventually.of_forall fun u => (hk.int u).aestronglyMeasurable)
    (hk.int t) (hk.meas t)
    ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => hdom z hz) hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hz u _ =>
      (hk.jump_deriv hz u).differentiableAt.hasDerivAt)
  exact ⟨h.1, h.2.const_mul _⟩

theorem HeatRegular.lin_diffusion (hk : HeatRegular β V) :
    lin (V 0) (diffusion β V) =
      fun t => β / Real.Gamma (1-β) * ∫ z in Ioi (0 : ℝ), lin (V 0) (jump β V z) t := by
  funext t
  obtain ⟨hi, hd⟩ := hk.diffusion_deriv t
  simp only [lin, hd.deriv]
  rw [integral_sub (hi.const_mul _) ((hk.int t).const_mul _), integral_const_mul,
    integral_const_mul, diffusion]
  ring

theorem HeatRegular.lin_jump_ge (hk : HeatRegular β V) {z : ℝ} (hz : 0 < z) (t : ℝ) :
    z ^ (-(1 + β)) * (heatDen V 0 t - heatDen V z t) ≤ lin (V 0) (jump β V z) t := by
  have hpow := Real.rpow_nonneg hz.le (-(1 + β))
  calc
    _ ≤ z ^ (-(1 + β)) * (lin (V 0) (V 0) t - lin (V 0) (V z) t) := by
      rw [lin_self (hk.pos 0 t le_rfl)]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (lin_le_den _ (hk.pos z t hz.le)) _) hpow
    _ = _ := by
      simp only [lin, (hk.jump_deriv hz t).deriv]
      rw [jump]
      ring

/-- The integrated first variation in the direction of positive dissipation
is nonnegative whenever the Poisson extensions have no larger energy. -/
theorem heat_nonneg (hb : 0 < β) (h1 : β < 1) (hk : HeatRegular β V)
    (hi : ∀ z, 0 ≤ z → Integrable (heatDen V z))
    (hd : ∀ z, 0 < z → (∫ t, heatDen V z t) ≤ ∫ t, heatDen V 0 t) :
    Differentiable ℝ (diffusion β V) ∧ Integrable (lin (V 0) (diffusion β V)) ∧
      0 ≤ ∫ t, lin (V 0) (diffusion β V) t := by
  refine ⟨fun t => (hk.diffusion_deriv t).2.differentiableAt, ?_⟩
  rw [hk.lin_diffusion]
  refine ⟨hk.prod.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hk.prod]
  refine mul_nonneg (div_pos hb (Real.Gamma_pos_of_pos (sub_pos.mpr h1))).le
    (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hk.prod.prod_right_ae] with z hz hzi
  have hp : 0 < z := hz
  have h0 := hi 0 le_rfl
  have h := hi z hp.le
  refine le_trans ?_ (integral_mono ((h0.sub h).const_mul (z ^ (-(1 + β)))) hzi
    (hk.lin_jump_ge hp))
  rw [integral_const_mul, integral_sub' h0 h]
  exact mul_nonneg (Real.rpow_nonneg hp.le _) (sub_nonneg.mpr (hd z hp))

end DSQG.Fisher
