/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Basic

/-! # An odd Fourier comparison field with the first vertical sine removed -/

@[expose] public section
noncomputable section
namespace DSQG.North

private def sineField : Field := fun k =>
  (if k = (0, -1) then Complex.I * ((1 / 2 : ℝ) : ℂ) else 0) -
  (if k = (0, 1) then Complex.I * ((1 / 2 : ℝ) : ℂ) else 0)

private theorem sine_anti : anti sineField := by
  intro k
  have hp : flip k = (0, 1) ↔ k = (0, -1) := by
    simp [flip, Prod.ext_iff, neg_eq_iff_eq_neg]
  have hm : flip k = (0, -1) ↔ k = (0, 1) := by
    simp [flip, Prod.ext_iff, neg_eq_iff_eq_neg]
  simp only [sineField, hp, hm, neg_sub]

private def sineModes : Finset Mode := {(0, 1), (0, -1)}

private theorem sine_off {k : Mode} (hk : k ∉ sineModes) : sineField k = 0 := by
  simp only [sineModes, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [sineField, hk.1, hk.2]

private theorem sine_rapid : Rapid sineField := by
  intro m
  exact summable_of_ne_finset_zero (s := sineModes) fun k hk => by simp [sine_off hk]

private theorem sine_diss (β : ℝ) : diss β sineField = sineField := by
  funext k
  by_cases hk : k ∈ sineModes
  · simp only [sineModes, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num [diss, radius, Real.one_rpow]
  · simp [diss, sine_off hk]

private theorem sine_scalar (x : Point) : scalar sineField x = Real.sin x.2 := by
  have hi (k : Mode) :
      (phase k x).im = Real.sin ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) := by
    simp [phase, Complex.exp_im]
  unfold scalar synth
  rw [tsum_eq_sum (s := sineModes) (fun k hk => by simp [sine_off hk])]
  norm_num [sineModes, sineField, Complex.mul_re, hi]
  ring

private theorem rapid_power {a : Field} (ha : Rapid a) (β : ℝ) : Rapid (diss β a) := by
  rcases le_or_gt 0 β with hb | hb
  · exact ha.diss hb
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left ?_ (weight_nonneg m k)) (ha m)
  rw [diss, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases hk : k = 0
  · simp [hk, Real.zero_rpow hb.ne]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_radius hk) hb.le

private theorem rapid_difference {a : Field} (ha : Rapid a) (σ c : ℝ) :
    Rapid (scaleField σ a - scaleField c sineField) := by
  intro m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => ?_) (((ha.scale σ) m).add ((sine_rapid.scale c) m))
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_nonneg m k)).trans_eq
    (mul_add _ _ _)

private theorem scalar_difference {a : Field} (ha : Rapid a) (σ c : ℝ) (x : Point) :
    scalar (scaleField σ a - scaleField c sineField) x =
      σ * scalar a x - c * Real.sin x.2 := by
  rw [← sine_scalar x]
  apply ((rapid_difference ha σ c).hasSum_scalar x).unique
  refine (((ha.hasSum_scalar x).mul_left σ).sub
    ((sine_rapid.hasSum_scalar x).mul_left c)).congr_fun fun k => ?_
  simp only [Pi.sub_apply, scaleField, sub_mul, mul_assoc, Complex.sub_re, Complex.re_ofReal_mul]

/-- Subtracting the first vertical sine preserves odd symmetry and rapid decay.
Its dissipation multiplier is one for every real power. -/
theorem sine_difference {a : Field} (ha : Rapid a) (h : anti a) (σ c β : ℝ) :
    ∃ b : Field, Rapid b ∧ anti b ∧
      (∀ x : Point, scalar b x = σ * scalar a x - c * Real.sin x.2) ∧
      (∀ x : Point, scalar (diss β b) x =
        σ * scalar (diss β a) x - c * Real.sin x.2) := by
  refine ⟨_, rapid_difference ha σ c, ?_, scalar_difference ha σ c, ?_⟩
  · intro k
    simp only [Pi.sub_apply, scaleField, h k, sine_anti k]
    ring
  · have hd : diss β (scaleField σ a - scaleField c sineField) =
        scaleField σ (diss β a) - scaleField c sineField := by
      funext k
      have hs := congrFun (sine_diss β) k
      simp only [diss] at hs
      simp only [diss, Pi.sub_apply, scaleField, mul_sub]
      rw [mul_left_comm _ (σ : ℂ), mul_left_comm _ (c : ℂ), hs]
    rw [hd]
    exact scalar_difference (rapid_power ha β) σ c

end DSQG.North
