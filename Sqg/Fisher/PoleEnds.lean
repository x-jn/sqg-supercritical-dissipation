/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example

/-! # Limits of the pole profile and its Fisher density -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

open Filter Topology

private theorem ends_D (t : ℝ) :
    HasDerivAt (D 0) (2 * Real.exp t ^ 2) t := by
  convert ((Real.hasDerivAt_exp t).pow 2).const_add ((1 + 0 : ℝ)^2) using 1
  · rfl
  · norm_num
    ring

private theorem ends_dg (t : ℝ) : HasDerivAt g (-2 * g t * (1 - g t)) t := by
  convert (hasDerivAt_const t (1 : ℝ)).div (ends_D t) (D_pos 0 t).ne' using 1
  · rfl
  · unfold g D
    norm_num
    field_simp
    ring

private theorem ends_trace : V 0 = fun t => 2 * g t ^ 2 := by
  funext t
  simp [V, g, div_eq_mul_inv]

private theorem ends_df (t : ℝ) : HasDerivAt (V 0) (-8 * g t ^ 2 * (1 - g t)) t := by
  rw [ends_trace]
  convert ((ends_dg t).pow 2).const_mul 2 using 1
  norm_num
  ring

/-- In terms of the stream the two endpoint limits are both zeros of the
same polynomial. -/
theorem ends_density : den (V 0) = fun t => 32 * g t ^ 2 * (1 - g t) ^ 2 := by
  funext t
  have hg : 0 < g t := one_div_pos.mpr (D_pos 0 t)
  rw [den, (ends_df t).deriv, ends_trace]
  dsimp only
  field_simp
  ring

theorem endpoints : Endpoints (V 0) g := by
  have dg : Differentiable ℝ g := fun t => (ends_dg t).differentiableAt
  have hl : Tendsto g atBot (𝓝 1) := by
    have hd : Tendsto (D 0) atBot (𝓝 1) := by
      have h := (Real.tendsto_exp_atBot.pow 2).const_add ((1 + 0 : ℝ)^2)
      rw [show (1 + 0 : ℝ)^2 + 0^2 = 1 by norm_num] at h
      exact h
    simpa [g] using! (tendsto_const_nhds (x := (1 : ℝ))).div hd one_ne_zero
  have hr : Tendsto g atTop (𝓝 0) := by
    have hd : Tendsto (D 0) atTop atTop :=
      tendsto_atTop_add_const_left _ ((1 + 0 : ℝ)^2)
        ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_exp_atTop)
    unfold g
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hd
  refine ⟨fun t => (ends_df t).differentiableAt, ?_, dg, ?_, ?_, ⟨1, hl⟩, ⟨0, hr⟩, ?_, ?_⟩
  · rw [show deriv (V 0) = fun t => -8 * g t ^ 2 * (1 - g t) from
        funext fun t => (ends_df t).deriv]
    fun_prop
  · rw [show deriv g = fun t => -2 * g t * (1 - g t) from funext fun t => (ends_dg t).deriv]
    fun_prop
  · rw [ends_trace]
    simpa using! (hr.pow 2).const_mul 2
  · rw [ends_density]
    simpa using! ((hl.pow 2).const_mul 32).mul ((hl.const_sub 1).pow 2)
  · rw [ends_density]
    simpa using! ((hr.pow 2).const_mul 32).mul ((hr.const_sub 1).pow 2)

end DSQG.Fisher.Pole

