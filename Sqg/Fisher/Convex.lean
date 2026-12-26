/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Jets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrating the logarithmic radial Bochner inequality

Only the energy itself needs a single integrable majorant up to the boundary
and for all heights. Its vertical derivatives need local majorants at positive
heights. Integrability in the logarithmic variable cancels the boundary flux.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Set Filter Topology

/-- Differentiation data in the open half-line of heights. -/
structure Vertical (U : Lift) : Prop where
  diff : ∀ z : ℝ, 0 < z → ∀ t, DifferentiableAt ℝ (fun y => U y t) z
  meas : ∀ z : ℝ, 0 < z → AEStronglyMeasurable (az U z) volume
  bound : ∀ z : ℝ, 0 < z → ∃ s ∈ 𝓝 z, ∃ b : RFun,
    Integrable b ∧ ∀ y ∈ s, ∀ t, ‖az U y t‖ ≤ b t

/-- Regularity and decay assumptions for the two densities. -/
structure Decay (U W : Lift) : Prop where
  meas : ∀ z : ℝ, 0 ≤ z → AEStronglyMeasurable (U z) volume
  dom : ∃ b : RFun, Integrable b ∧ ∀ z : ℝ, 0 ≤ z → ∀ t, ‖U z t‖ ≤ b t
  cont : ∀ t, ContinuousOn (fun z => U z t) (Ici 0)
  first : Vertical U
  second : Vertical (az U)
  radial : ∀ z : ℝ, 0 < z → Differentiable ℝ (W z)
  radial' : ∀ z : ℝ, 0 < z → Differentiable ℝ (atLog W z)
  decay : ∀ z : ℝ, 0 < z → Integrable (W z) ∧ Integrable (atLog W z) ∧
    Integrable (atLog (atLog W) z)

variable {U W : Lift}

theorem Decay.int (hd : Decay U W) (s : ℝ) (hs : 0 ≤ s) : Integrable (U s) := by
  obtain ⟨b,hb,h⟩ := hd.dom
  exact hb.mono' (hd.meas s hs) (Eventually.of_forall (h s hs))

private theorem Vertical.integrate (hv : Vertical U)
    (hi : ∀ z : ℝ, 0 < z → Integrable (U z)) (z : ℝ) (hz : 0 < z) :
    Integrable (az U z) ∧ HasDerivAt (fun y => ∫ t, U y t) (∫ t, az U z t) z := by
  obtain ⟨s, hs, b, hb, h⟩ := hv.bound z hz
  have hpos : Ioi (0 : ℝ) ∈ 𝓝 z := Ioi_mem_nhds hz
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U) (F' := az U) (inter_mem hs hpos) ?_ (hi z hz) (hv.meas z hz) ?_ hb ?_
  · filter_upwards [hpos] with y hy using (hi y hy).aestronglyMeasurable
  · exact Eventually.of_forall fun t y hy => h y hy.1 t
  · exact Eventually.of_forall fun t y hy => (hv.diff y hy.2 t).hasDerivAt

/-- The radial terms contribute exactly zero to the integrated inequality. -/
theorem Decay.total_lower (hd : Decay U W) (z : ℝ) (hz : 0 < z)
    (hi : Integrable (az (az U) z))
    {k : RFun} (hk : Integrable k)
    (hsub : ∀ t, k t ≤ az (az U) z t + atLog (atLog W) z t + atLog W z t) :
    (∫ t, k t) ≤ ∫ t, az (az U) z t := by
  obtain ⟨i₀, i₁, i₂⟩ := hd.decay z hz
  have e₁ : ∫ t, atLog W z t = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun t => (hd.radial z hz t).hasDerivAt) i₁ i₀
  have e₂ : ∫ t, atLog (atLog W) z t = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun t => (hd.radial' z hz t).hasDerivAt) i₂ i₁
  have hi₂ : Integrable (fun t => az (az U) z t + atLog (atLog W) z t) := hi.add i₂
  have h : (∫ t, k t) ≤ ∫ t, az (az U) z t + atLog (atLog W) z t + atLog W z t :=
    integral_mono hk (hi₂.add i₁) hsub
  rw [integral_add hi₂ i₁, integral_add hi i₂, e₁, e₂, add_zero, add_zero] at h
  exact h

theorem Decay.total_nonneg (hd : Decay U W) (z : ℝ) (hz : 0 < z)
    (hi : Integrable (az (az U) z))
    (hsub : ∀ t, 0 ≤ az (az U) z t + atLog (atLog W) z t + atLog W z t) :
    0 ≤ ∫ t, az (az U) z t := by
  simpa using hd.total_lower z hz hi (k := fun _ => 0) (integrable_zero _ _ _) hsub

theorem Decay.convex (hd : Decay U W)
    (hsub : ∀ z t : ℝ, 0 < z → 0 ≤ az (az U) z t + atLog (atLog W) z t + atLog W z t) :
    ConvexOn ℝ (Ici 0) (fun z => ∫ t, U z t) := by
  have h₁ := hd.first.integrate (fun z hz => hd.int z hz.le)
  have h₂ := hd.second.integrate (fun z hz => (h₁ z hz).1)
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := fun z => ∫ t, az U z t) (f'' := fun z => ∫ t, az (az U) z t)
  · obtain ⟨b,hb,h⟩ := hd.dom
    exact continuousOn_of_dominated (F := U) hd.meas
      (fun z hz => Eventually.of_forall (h z hz)) hb (Eventually.of_forall hd.cont)
  · rw [interior_Ici]
    exact fun z hz => (h₁ z hz).2.hasDerivWithinAt
  · rw [interior_Ici]
    exact fun z hz => (h₂ z hz).2.hasDerivWithinAt
  · rw [interior_Ici]
    exact fun z hz => hd.total_nonneg z hz (h₂ z hz).1 (fun t => hsub z t hz)

private theorem convex_anti {f : RFun} (hc : ConvexOn ℝ (Ici 0) f)
    {B : ℝ} (hu : ∀ z : ℝ, 0 ≤ z → f z ≤ B) : AntitoneOn f (Ici 0) := by
  intro a ha s hs has
  rcases has.eq_or_lt with he|hlt
  · exact le_of_eq (congrArg f he.symm)
  by_contra! h
  let k := (f s - f a) / (s - a)
  have hk : 0 < k := div_pos (sub_pos.mpr h) (sub_pos.mpr hlt)
  let z := s + (B - f s + 1) / k
  have hz : s < z := lt_add_of_pos_right _ (div_pos (by linarith [hu s hs]) hk)
  have hz₀ := le_trans (show 0 ≤ s from hs) hz.le
  have slope : k ≤ (f z - f s) / (z - s) := hc.slope_mono_adjacent ha hz₀ hlt hz
  have contra := (le_div_iff₀ (sub_pos.mpr hz)).mp slope
  rw [show z - s = (B - f s + 1) / k by simp [z], mul_div_cancel₀ _ hk.ne'] at contra
  linarith [hu z hz₀]

/-- A bounded-above convex function on the half-line cannot increase. -/
theorem Decay.anti (hd : Decay U W)
    (hsub : ∀ z t : ℝ, 0 < z → 0 ≤ az (az U) z t + atLog (atLog W) z t + atLog W z t) :
    AntitoneOn (fun z => ∫ t, U z t) (Ici 0) := by
  obtain ⟨b,hb,h⟩ := hd.dom
  apply convex_anti (hd.convex hsub) (B := ∫ t, b t)
  intro z hz
  exact integral_mono (hd.int z hz) hb (fun t => (le_abs_self _).trans (h z hz t))

theorem integrated_le {U W : Lift} (hd : Decay U W)
    (hsub : ∀ z t : ℝ, 0 < z → 0 ≤ az (az U) z t + atLog (atLog W) z t + atLog W z t)
    (s : ℝ) (hs : 0 < s) :
    (∫ t, U s t) ≤ ∫ t, U 0 t :=
  hd.anti hsub (show (0:ℝ) ∈ Ici 0 from le_rfl) hs.le hs.le

/-- The energy loss up to height s controls the first vertical moment of
any nonnegative lower bound for the pointwise Bochner expression between
two positive heights a and s. In particular the lower bound 4 W is usable. -/
theorem integrated_gain {K : Lift} (hd : Decay U W)
    (hK : ∀ z : ℝ, 0 < z → Integrable (K z))
    (hpos : ∀ z t : ℝ, 0 < z → 0 ≤ K z t)
    (hsub : ∀ z t : ℝ, 0 < z → K z t ≤ az (az U) z t + atLog (atLog W) z t + atLog W z t)
    {a s : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hint : IntegrableOn (fun z => z * ∫ t, K z t) (Icc a s)) :
    (∫ z in a..s, z * ∫ t, K z t) ≤ (∫ t, U 0 t) - ∫ t, U s t := by
  let f : RFun := fun z => ∫ t, U z t
  let g : RFun := fun z => ∫ t, az U z t
  let k : RFun := fun z => ∫ t, az (az U) z t
  have h₁ := hd.first.integrate (fun z hz => hd.int z hz.le)
  have h₂ := hd.second.integrate (fun z hz => (h₁ z hz).1)
  have hsub' := fun z t hz => (hpos z t hz).trans (hsub z t hz)
  have hc : ConvexOn ℝ (Ici 0) f := hd.convex hsub'
  have hm : AntitoneOn f (Ici 0) := hd.anti hsub'
  have hs := ha.trans_le has
  have hs₁ : s < s + 1 := lt_add_one _
  have hlo := hc.slope_le_of_hasDerivAt (show (0:ℝ) ∈ Ici 0 from le_rfl)
    ha.le ha (h₁ a ha).2
  have hhi := hc.le_slope_of_hasDerivAt hs.le (hs.trans hs₁).le hs₁ (h₁ s hs).2
  rw [slope_def_field,sub_zero] at hlo
  rw [slope_def_field,add_sub_cancel_left,div_one] at hhi
  have low : f a - f 0 ≤ g a * a := (div_le_iff₀ ha).mp hlo
  have high : g s ≤ 0 := hhi.trans (sub_nonpos.mpr (hm hs.le (hs.trans hs₁).le hs₁.le))
  have der : ∀ z : ℝ, 0 < z →
      HasDerivAt (fun y => y * g y - f y) (z * k z) z := by
    intro z hz
    convert ((hasDerivAt_id' z).mul (h₂ z hz).2).sub (h₁ z hz).2 using 1
    dsimp [k]
    ring
  have hgain : (∫ z in a..s, z * ∫ t, K z t) ≤ s * g s - f s - (a * g a - f a) := by
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun z => z * g z - f z) (g' := fun z => z * k z) has
      (fun z hz => (der z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (der z (ha.trans hz.1)).hasDerivWithinAt) hint ?_
    intro z hz
    have hz' := ha.trans hz.1
    exact mul_le_mul_of_nonneg_left
      (hd.total_lower z hz' (h₂ z hz').1 (hK z hz') (fun t => hsub z t hz')) hz'.le
  exact hgain.trans (show s * g s - f s - (a * g a - f a) ≤ f 0 - f s by
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le high])

end DSQG.Fisher
