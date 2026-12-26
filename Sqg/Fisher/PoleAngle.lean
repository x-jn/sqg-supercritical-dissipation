/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Angular regularity for the explicit pole

The closed sector lies in the open set where sin φ > -1/2. The same
integrable majorant in logarithmic radius controls the trace and both
angular derivatives throughout this set.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

open MeasureTheory Set Filter Real
open scoped Topology

private def X (φ t : ℝ) := 1 / P φ t - 1
private def Y (φ t : ℝ) := 2 * exp t / P φ t ^ 2
private def Z (φ t : ℝ) := 4 * (exp t / P φ t) * Y φ t

private theorem sector {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    1/2 ≤ P φ t ∧ exp t ≤ P φ t := by
  have hh := mul_le_mul_of_nonneg_left h.le (exp_pos t).le
  unfold P
  constructor <;> nlinarith [sq_nonneg (exp t - 1), sq_nonneg (exp t - 1/2)]

private theorem pos {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) : 0 < P φ t :=
  lt_of_lt_of_le (by norm_num) (sector h t).1

private theorem dP (φ t : ℝ) :
    HasDerivAt (fun θ => P θ t) (2 * exp t * cos φ) φ := by
  exact (((hasDerivAt_sin φ).const_mul (2 * exp t)).const_add 1).add_const _

private theorem dX {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    HasDerivAt (fun θ => X θ t) (-cos φ * Y φ t) φ := by
  refine (((hasDerivAt_const φ (1 : ℝ)).div (dP φ t) (pos h t).ne').sub_const 1).congr_deriv ?_
  unfold Y
  ring

private theorem dY {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    HasDerivAt (fun θ => Y θ t) (-cos φ * Z φ t) φ := by
  have hp := pos h t
  refine ((hasDerivAt_const φ (2 * exp t)).div ((dP φ t).pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv ?_
  unfold Z Y
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem dW_aux {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    HasDerivAt (fun θ => W θ t) (exp (-t/2) * (-sin φ * X φ t - cos φ ^ 2 * Y φ t)) φ := by
  refine (((hasDerivAt_cos φ).const_mul (exp (-t/2))).mul (dX h t)).congr_deriv ?_
  ring

private theorem u_eq {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    U φ t = exp (-t/2) * (-sin φ * X φ t - cos φ ^ 2 * Y φ t) :=
  (dW_aux h t).deriv

private theorem dW {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    HasDerivAt (fun θ => W θ t) (U φ t) φ := by
  rw [u_eq h]
  exact dW_aux h t

private theorem dU_aux {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    HasDerivAt (fun θ => U θ t)
      (exp (-t/2) * (-cos φ * X φ t + 3 * sin φ * cos φ * Y φ t + cos φ ^ 3 * Z φ t)) φ := by
  have hu := ((((hasDerivAt_sin φ).neg.mul (dX h t)).sub
    (((hasDerivAt_cos φ).pow 2).mul (dY h t))).const_mul (exp (-t/2)))
  refine (hu.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  · filter_upwards [continuous_sin.continuousAt.eventually (lt_mem_nhds h)] with θ hθ
    exact u_eq hθ t

private theorem q_eq {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    Q φ t = exp (-t/2) * (-cos φ * X φ t + 3 * sin φ * cos φ * Y φ t + cos φ ^ 3 * Z φ t) :=
  (dU_aux h t).deriv

private theorem dU {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    HasDerivAt (fun θ => U θ t) (Q φ t) φ := by
  rw [q_eq h]
  exact dU_aux h t

private theorem bounds {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    |X φ t| ≤ 5 * min 1 (exp t) ∧ |Y φ t| ≤ 8 * min 1 (exp t) ∧
    |Z φ t| ≤ 32 * min 1 (exp t) := by
  have hp := pos h t
  have he := exp_pos t
  obtain ⟨hl, hr⟩ := sector h t
  have ha : exp t / P φ t ≤ 1 := (div_le_one hp).mpr hr
  have hi : 1 / P φ t ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have ha' : 0 ≤ exp t / P φ t := by positivity
  have hb : exp t / P φ t ≤ 2 * exp t := by
    nlinarith [mul_le_mul_of_nonneg_right hi he.le,
      show exp t / P φ t = 1 / P φ t * exp t by ring]
  have hx : |X φ t| ≤ 5 * min 1 (exp t) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · have hz : 0 ≤ 1 / P φ t := by positivity
      unfold X
      rw [abs_le]
      constructor <;> linarith
    · have heq : X φ t = -(2 * sin φ * (exp t / P φ t) + exp t * (exp t / P φ t)) := by
        unfold X
        field_simp
        unfold P
        ring
      rw [heq, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha', abs_of_pos he, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_right (abs_sin_le_one φ) ha',
        mul_le_mul_of_nonneg_left ha he.le]
  have hy0 : 0 ≤ Y φ t := by unfold Y; positivity
  have hy : |Y φ t| ≤ 8 * min 1 (exp t) := by
    rw [abs_of_nonneg hy0, mul_min_of_nonneg _ _ (by norm_num)]
    have h1 : Y φ t ≤ 4 * (exp t / P φ t) := by
      rw [show Y φ t = 2 * (1 / P φ t) * (exp t / P φ t) by unfold Y; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) ha'
    apply le_min <;> linarith
  refine ⟨hx, hy, ?_⟩
  unfold Z
  rw [abs_mul, abs_mul, abs_of_nonneg ha', abs_of_pos (by norm_num : (0:ℝ) < 4)]
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (Y φ t))]

private def env (t : ℝ) := 64 * exp (-|t| / 2)

private theorem env_int : Integrable env := by
  unfold env
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic (a := 1/2) (by norm_num) 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (show t ≤ 0 from ht)]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (show 0 < t from ht)]
    ring_nf

private theorem env_bound {φ : ℝ} (h : -(1/2:ℝ) < sin φ) (t : ℝ) :
    |W φ t| ≤ env t ∧ |U φ t| ≤ env t ∧ |Q φ t| ≤ env t := by
  obtain ⟨hx, hy, hz⟩ := bounds h t
  have hm : 0 ≤ min 1 (exp t) := le_min zero_le_one (exp_pos t).le
  have heq : env t = exp (-t/2) * (64 * min 1 (exp t)) := by
    unfold env
    rcases le_total t 0 with h0 | h0
    · rw [min_eq_right (exp_le_one_iff.mpr h0), abs_of_nonpos h0,
        show -(-t)/2 = -t/2 + t by ring, exp_add]
      ring
    · rw [min_eq_left (one_le_exp_iff.mpr h0), abs_of_nonneg h0]
      ring
  have hs := abs_sin_le_one φ
  have hc := abs_cos_le_one φ
  have he := exp_pos (-t/2)
  rw [u_eq h, q_eq h, heq, show W φ t = exp (-t/2) * (cos φ * X φ t) by
    unfold W X; ring]
  simp only [abs_mul (exp (-t/2)), abs_of_pos he]
  refine ⟨mul_le_mul_of_nonneg_left ?_ he.le, mul_le_mul_of_nonneg_left ?_ he.le,
    mul_le_mul_of_nonneg_left ?_ he.le⟩
  · rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (X φ t))]
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_pow]
    nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (X φ t)),
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hc (n:=2)) (abs_nonneg (Y φ t))]
  · refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    simp only [abs_mul, abs_neg, abs_pow, abs_of_pos (show (0:ℝ)<3 by norm_num)]
    have hsc : 3 * |sin φ| * |cos φ| ≤ 3 := by nlinarith [mul_le_mul hs hc (abs_nonneg _) zero_le_one]
    nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (X φ t)),
      mul_le_mul_of_nonneg_right hsc (abs_nonneg (Y φ t)),
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hc (n:=3)) (abs_nonneg (Z φ t))]

private theorem angle_int {φ : ℝ} (h : -(1/2:ℝ) < sin φ) :
    Integrable (W φ) ∧ Integrable (U φ) ∧ Integrable (Q φ) := by
  have hp : Continuous (P φ) := by unfold P; fun_prop
  have hp0 : ∀ t, P φ t ≠ 0 := fun t => (pos h t).ne'
  have hx : Continuous (X φ) := (continuous_const.div hp hp0).sub continuous_const
  have hy : Continuous (Y φ) :=
    (continuous_const.mul continuous_exp).div (hp.pow 2) fun t => pow_ne_zero 2 (hp0 t)
  have hz : Continuous (Z φ) := (continuous_const.mul (continuous_exp.div hp hp0)).mul hy
  have hw : Continuous (W φ) :=
    ((show Continuous (fun t : ℝ => exp (-t/2)) by fun_prop).mul continuous_const).mul hx
  have hu : Continuous (U φ) := by
    rw [show U φ = _ from funext (u_eq h)]
    fun_prop
  have hq : Continuous (Q φ) := by
    rw [show Q φ = _ from funext (q_eq h)]
    fun_prop
  refine ⟨env_int.mono' hw.aestronglyMeasurable ?_,
    env_int.mono' hu.aestronglyMeasurable ?_, env_int.mono' hq.aestronglyMeasurable ?_⟩
  · exact ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact (env_bound h t).1
  · exact ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact (env_bound h t).2.1
  · exact ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact (env_bound h t).2.2

private theorem inside {φ : ℝ} (h : φ ∈ Icc (0:ℝ) (Real.pi/2)) :
    ∀ᶠ θ in 𝓝 φ, -(1/2:ℝ) < sin θ := by
  have h0 := sin_nonneg_of_nonneg_of_le_pi h.1 (h.2.trans (half_le_self Real.pi_pos.le))
  exact continuous_sin.continuousAt.eventually (lt_mem_nhds (by linarith : -(1/2:ℝ) < sin φ))

theorem angle : AngleRegular W U ∧ AngleRegular U Q := by
  constructor
  · intro φ hφ
    refine ⟨env, env_int, (inside hφ).mono ?_⟩
    intro θ h
    obtain ⟨hw, hu, _⟩ := angle_int h
    exact ⟨hw, hu, fun t => ⟨(env_bound h t).2.1, dW h t⟩⟩
  · intro φ hφ
    refine ⟨env, env_int, (inside hφ).mono ?_⟩
    intro θ h
    obtain ⟨_, hu, hq⟩ := angle_int h
    exact ⟨hu, hq, fun t => ⟨(env_bound h t).2.2, dU h t⟩⟩

end DSQG.Fisher.Pole
