/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.PoleDecayJets
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Non-emptiness of the integrated convexity assumptions

We bound the two densities, their first and second derivatives in height
and logarithmic radius respectively, by a single exponential envelope.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole.DecayCalc

open MeasureTheory Real Set

def env (t : ℝ) := 4096 * exp (-|t|)

theorem int_env : Integrable env := by
  have h : Integrable (fun t : ℝ => exp (-|t|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
    refine IntegrableOn.union ((integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic)
      ((integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi)
    · intro t ht
      simp [abs_of_nonpos (show t ≤ 0 from ht)]
    · intro t ht
      simp [abs_of_pos (show 0 < t from ht)]
  exact h.const_mul 4096

variable {z : ℝ} (hz : 0 ≤ z) (t : ℝ)
include hz

private theorem one_D : 1 ≤ D z t := by
  unfold D
  nlinarith [sq_nonneg z, sq_nonneg (exp t)]

private theorem deflate :
    0 ≤ exp t / D z t ∧ exp t / D z t ≤ exp (-|t|) := by
  have hp := D_pos z t
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hp]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos t)]
    unfold D
    nlinarith [sq_nonneg (1+z)]
  · rw [abs_of_nonpos h, neg_neg]
    exact le_mul_of_one_le_right (exp_pos _).le (one_D hz t)

private theorem aD : (1+z) / D z t ∈ Icc (0:ℝ) 1 := by
  have hp := D_pos z t
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  unfold D
  nlinarith [sq_nonneg z, sq_nonneg (exp t)]

private theorem cD : 1 / D z t ∈ Icc (0:ℝ) 1 := by
  have hp := D_pos z t
  exact ⟨by positivity, (div_le_one hp).mpr (one_D hz t)⟩

omit hz in
private theorem kD (z : ℝ) : K z t ∈ Icc (0:ℝ) 1 := by
  have hp := D_pos z t
  unfold K
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  unfold D
  exact le_add_of_nonneg_left (sq_nonneg _)

omit hz in
private theorem lD (z : ℝ) : L z t ∈ Icc (0:ℝ) 1 := by
  have hp := D_pos z t
  unfold L
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  unfold D
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem factor_le {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |32 * a * b * (exp t / D z t)^2| ≤ 32 * exp (-|t|) := by
  obtain ⟨ha₀,ha₁⟩ := ha
  obtain ⟨hb₀,hb₁⟩ := hb
  obtain ⟨h₀,h₁⟩ := deflate hz t
  have h₂ : exp t / D z t ≤ 1 :=
    h₁.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t)))
  have h₃ := (sq_le h₀ h₂).trans h₁
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 32 * (1:ℝ) * 1 * exp (-|t|) := by gcongr
    _ = _ := by ring

private theorem H_le : |H z t| ≤ 32 * exp (-|t|) := by
  rw [show H z t = 32 * ((1+z)/D z t) * K z t * (exp t / D z t)^2 by
    unfold H K; ring]
  exact factor_le hz t (aD hz t) (kD t z)

private theorem Y_le : |32 * exp t^4 / D z t^4| ≤ 32 * exp (-|t|) := by
  rw [show 32 * exp t^4 / D z t^4 = 32 * (1/D z t) * K z t * (exp t / D z t)^2 by
    unfold K; ring]
  exact factor_le hz t (cD hz t) (kD t z)

private theorem R_le : |R z t| ≤ 32 * exp (-|t|) := by
  rw [show R z t = 32 * ((1+z)/D z t) * (1/D z t) * (exp t / D z t)^2 by
    unfold R; ring]
  exact factor_le hz t (aD hz t) (cD hz t)

omit hz in
private theorem mul_env {c x : ℝ} (hc : |c| ≤ 100) (hx : |x| ≤ 32 * exp (-|t|)) :
    ‖c * x‖ ≤ env t := by
  rw [Real.norm_eq_abs, abs_mul, env]
  calc
    _ ≤ 100 * (32 * exp (-|t|)) := by gcongr
    _ ≤ _ := by linarith [exp_pos (-|t|)]

theorem H_env : ‖H z t‖ ≤ env t := by
  simpa using mul_env t (c := 1) (by norm_num) (H_le hz t)

theorem H₁_env : ‖H₁ z t‖ ≤ env t := by
  obtain ⟨hl,hu⟩ := lD t z
  exact mul_env t (c := 1 - 8 * L z t) (abs_le.mpr ⟨by linarith, by linarith⟩) (Y_le hz t)

theorem H₂_env : ‖H₂ z t‖ ≤ env t := by
  obtain ⟨hl,hu⟩ := lD t z
  unfold H₂
  apply mul_env t _ (H_le hz t)
  rw [abs_mul, abs_of_nonneg (cD hz t).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cD hz t).2).trans
    (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem R_env : ‖R z t‖ ≤ env t := by
  simpa using mul_env t (c := 1) (by norm_num) (R_le hz t)

theorem R₁_env : ‖R₁ z t‖ ≤ env t := by
  obtain ⟨hl,hu⟩ := kD t z
  exact mul_env t (c := 2 - 8 * K z t) (abs_le.mpr ⟨by linarith, by linarith⟩) (R_le hz t)

theorem R₂_env : ‖R₂ z t‖ ≤ env t := by
  obtain ⟨hl,hu⟩ := kD t z
  apply mul_env t _ (R_le hz t)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (K z t)], by nlinarith⟩

end DSQG.Fisher.Pole.DecayCalc

namespace DSQG.Fisher.Pole

open MeasureTheory Set Filter Topology DecayCalc

private theorem first : Vertical H := by
  constructor
  · exact fun z _ t => (dzH z t).differentiableAt
  · rw [azH]
    exact fun z _ => (continuous_H₁ z).aestronglyMeasurable
  · rw [azH]
    exact fun _ hz => ⟨Ioi 0, Ioi_mem_nhds hz, env, int_env, fun _ hy => H₁_env hy.le⟩

private theorem second : Vertical (az H) := by
  rw [azH]
  constructor
  · exact fun z _ t => (dzH₁ z t).differentiableAt
  · rw [azH₁]
    exact fun z _ => (continuous_H₂ z).aestronglyMeasurable
  · rw [azH₁]
    exact fun _ hz => ⟨Ioi 0, Ioi_mem_nhds hz, env, int_env, fun _ hy => H₂_env hy.le⟩

/-- For the pole extension, both Fisher densities and all the derivatives
needed to differentiate their integrals have a common exponential envelope. -/
theorem decay : Decay (heatDen V) (radDen V) := by
  rw [heat_eq, radial_eq]
  refine ⟨fun z _ => (continuous_H z).aestronglyMeasurable, ⟨env, int_env,
    fun _ hz => H_env hz⟩, ?_, first, second, ?_, ?_, ?_⟩
  · exact fun t _ _ => (dzH _ t).continuousAt.continuousWithinAt
  · exact fun z _ t => (dtR z t).differentiableAt
  · rw [logR]
    exact fun z _ t => (dtR₁ z t).differentiableAt
  · rw [logR, logR₁]
    intro z hz
    have h₀ : Continuous (R z) := continuous_iff_continuousAt.mpr fun t => (dtR z t).continuousAt
    have h₁ : Continuous (R₁ z) := continuous_iff_continuousAt.mpr fun t => (dtR₁ z t).continuousAt
    exact ⟨int_env.mono' h₀.aestronglyMeasurable (Eventually.of_forall (R_env hz.le)),
      int_env.mono' h₁.aestronglyMeasurable (Eventually.of_forall (R₁_env hz.le)),
      int_env.mono' (continuous_R₂ z).aestronglyMeasurable (Eventually.of_forall (R₂_env hz.le))⟩

end DSQG.Fisher.Pole
