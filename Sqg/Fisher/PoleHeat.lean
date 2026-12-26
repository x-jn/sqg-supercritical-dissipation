/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Poisson difference estimates for the explicit pole

Set d = D(0,t), q = d / D(z,t). The height differences in the scalar
and in its logarithmic derivative involve the factors q and q².
Retaining 1/d and the logarithmic derivative of the trace gives an
integrable bound at both ends of the logarithmic line.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

open MeasureTheory Set Filter Topology

private theorem dh (z t : ℝ) :
    HasDerivAt (V z) (-8 * (1+z) * Real.exp t ^ 2 / D z t ^ 3) t := by
  have hp := D_pos z t
  have hd : HasDerivAt (D z) (2 * Real.exp t ^ 2) t := by
    convert ((Real.hasDerivAt_exp t).fun_pow 2).const_add ((1+z)^2) using 1
    · rfl
    norm_num
    ring
  convert (hasDerivAt_const t (2 * (1+z))).div (hd.fun_pow 2) (by positivity) using 1
  · rfl
  norm_num
  field_simp
  ring

private theorem dj (β z t : ℝ) : deriv (jump β V z) t =
    (deriv (V 0) t - deriv (V z) t) * z ^ (-(1 + β)) := by
  have h := ((dh 0 t).differentiableAt.hasDerivAt.sub
    (dh z t).differentiableAt.hasDerivAt).mul_const (z ^ (-(1 + β)))
  exact h.deriv

private theorem low (t : ℝ) : 1 ≤ D 0 t := by unfold D; nlinarith [sq_nonneg (Real.exp t)]

private theorem gap_aux {z t : ℝ} (hz : 0 < z) :
    let q := D 0 t / D z t
    let a := (1+z) / D z t
    |1 / D 0 t - a * q| ≤ 7 * min 1 z ∧
    |1 / D 0 t - a * q ^ 2| ≤ 7 * min 1 z := by
  let q := D 0 t / D z t
  let a := (1+z) / D z t
  have hp := D_pos z t
  have h0 := D_pos 0 t
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : a ≤ 1 := by
    unfold a; rw [div_le_one hp]
    unfold D
    nlinarith [sq_nonneg (Real.exp t)]
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q ≤ 1 := by
    unfold q
    rw [div_le_one hp]
    unfold D
    nlinarith
  have hs : 1 - q ≤ 2 * z := by
    unfold q
    rw [sub_le_comm, le_div_iff₀ hp]
    have hza := mul_le_mul_of_nonneg_left ((div_le_one hp).mp hc) hz.le
    unfold D at *
    nlinarith
  have hd : 1 / D 0 t ≤ 1 := (div_le_one h0).mpr (low t)
  have h1 : 0 ≤ 1 / D 0 t := by positivity
  have he : 0 ≤ 1 / D z t := by positivity
  have he' : 1 / D z t ≤ 1 := by
    rw [div_le_one hp]
    exact (low t).trans ((div_le_one hp).mp hr)
  have hf : |1 / D 0 t - a| ≤ 3 * z := by
    have hid : 1 / D 0 t - a = (1 / D 0 t) * (1 - q) - (1 / D z t) * z := by
      unfold a q
      field_simp
      ring
    rw [hid, abs_le]
    constructor <;> nlinarith [mul_nonneg h1 (sub_nonneg.mpr hr), mul_nonneg he hz.le,
      mul_le_of_le_one_left (sub_nonneg.mpr hr) hd]
  have aux : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x ≤ 4 * z →
      |1 / D 0 t - a * x| ≤ 7 * min 1 z := by
    intro x hx hx' hx''
    have hm := mul_le_of_le_one_left hx hc
    have hu := mul_le_of_le_one_right ha hx'
    have hv := mul_le_of_le_one_left (sub_nonneg.mpr hx') hc
    obtain ⟨hf1, hf2⟩ := abs_le.mp hf
    rcases le_total z 1 with hz1 | hz1
    · rw [min_eq_right hz1, abs_le]
      constructor <;> linarith
    · rw [min_eq_left hz1, abs_le]
      constructor <;> linarith [mul_nonneg ha hx]
  refine ⟨aux q hq hr (by linarith), aux (q^2) (sq_nonneg q) ?_ ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (q-1)]

private theorem gap {z : ℝ} (hz : 0 < z) (t : ℝ) :
    |V 0 t - V z t| ≤ 56 * min 1 z / D 0 t ∧
      |deriv (V 0) t - deriv (V z) t| ≤ 56 * min 1 z / D 0 t := by
  have hp := D_pos z t
  have h0 := D_pos 0 t
  have hm : 0 ≤ min (1 : ℝ) z := le_min zero_le_one hz.le
  have he : Real.exp t ^ 2 ≤ D 0 t := by unfold D; nlinarith
  obtain ⟨h2,h3⟩ := gap_aux (t := t) hz
  constructor
  · have h : V 0 t - V z t =
        (2 / D 0 t) * (1 / D 0 t - (1+z) / D z t * (D 0 t / D z t)) := by
      unfold V
      field_simp
      ring
    rw [h, abs_mul, abs_of_pos (show 0 < 2 / D 0 t by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / D 0 t)).trans ?_
    field_simp
    linarith
  · have h : deriv (V 0) t - deriv (V z) t =
        -(8 * Real.exp t ^ 2 / D 0 t ^ 2) *
          (1 / D 0 t - (1+z) / D z t * (D 0 t / D z t) ^ 2) := by
      rw [(dh 0 t).deriv, (dh z t).deriv]
      field_simp
      ring
    rw [h, abs_mul, abs_neg, abs_of_pos (show 0 < 8 * Real.exp t ^ 2 / D 0 t ^ 2 by positivity)]
    refine (mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ 8 * Real.exp t ^ 2 / D 0 t ^ 2)).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he hm]

private def weight (β z : ℝ) := 56 * min 1 z * z ^ (-(1+β))

private theorem wpos (β : ℝ) {z : ℝ} (hz : 0 < z) : 0 < weight β z := by
  unfold weight
  exact mul_pos (mul_pos (by norm_num) (lt_min zero_lt_one hz)) (Real.rpow_pos_of_pos hz _)

private theorem gap_weight (β : ℝ) {z : ℝ} (hz : 0 < z) (t : ℝ) :
    |jump β V z t| ≤ weight β z / D 0 t ∧ |deriv (jump β V z) t| ≤ weight β z / D 0 t := by
  rw [dj, jump, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz (-(1+β)))]
  have hp := Real.rpow_nonneg hz.le (-(1+β))
  unfold weight
  rw [mul_div_right_comm]
  exact ⟨mul_le_mul_of_nonneg_right (gap hz t).1 hp, mul_le_mul_of_nonneg_right (gap hz t).2 hp⟩

private theorem coef (t : ℝ) :
    let b := |deriv (V 0) t / V 0 t|
    b ≤ 4 ∧ b / D 0 t ≤ 4 * Real.exp (-|t|) := by
  have hp := D_pos 0 t
  have he := Real.exp_pos t
  have hd : Real.exp t ^ 2 ≤ D 0 t := by unfold D; nlinarith
  have hc : |deriv (V 0) t / V 0 t| = 4 * Real.exp t ^ 2 / D 0 t := by
    have h : deriv (V 0) t / V 0 t = -(4 * Real.exp t ^ 2 / D 0 t) := by
      rw [(dh 0 t).deriv, V]
      field_simp
      ring
    rw [h,abs_neg,abs_of_pos (by positivity : 0 < 4 * Real.exp t ^ 2 / D 0 t)]
  have he1 : Real.exp t / D 0 t ≤ 1 := by
    rw [div_le_one hp]
    unfold D
    nlinarith [sq_nonneg (Real.exp t - 1)]
  have he2 : Real.exp t / D 0 t ≤ Real.exp (-|t|) := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, neg_neg]
      exact div_le_self he.le (low t)
    · rw [abs_of_nonneg ht, Real.exp_neg]
      field_simp
      exact hd
  dsimp only
  rw [hc]
  refine ⟨(div_le_iff₀ hp).mpr (by linarith), ?_⟩
  calc
    _ = 4 * (Real.exp t / D 0 t * (Real.exp t / D 0 t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
      (by positivity : 0 ≤ Real.exp t / D 0 t) he1).trans he2) (by norm_num)

private theorem product_bound (β : ℝ) {z : ℝ} (hz : 0 < z) (t : ℝ) :
    ‖lin (V 0) (jump β V z) t‖ ≤ weight β z * (24 * Real.exp (-|t|)) := by
  have hp := D_pos 0 t
  have hw := wpos β hz
  obtain ⟨h0, h1⟩ := gap_weight β hz t
  obtain ⟨hb, he⟩ := coef t
  let b := |deriv (V 0) t / V 0 t|
  have hb0 : 0 ≤ b := abs_nonneg _
  rw [Real.norm_eq_abs, lin]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * b * (weight β z / D 0 t) + (4*b) * (weight β z / D 0 t) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul (show b^2 ≤ 4*b by nlinarith) h0 (abs_nonneg _) (by positivity))
    _ = weight β z * (6 * (b / D 0 t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hw.le

private theorem w_int {β : ℝ} (hb : 0 < β) (hu : β < 1) :
    IntegrableOn (weight β) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun z : ℝ => z ^ (-β)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < -β)).1
    refine (hi.integrable.const_mul (56:ℝ)).congr <| ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro z hz
    have hp : 0 < z := hz.1
    rw [weight, min_eq_right hz.2, show -(1+β) = -1 + -β by ring,
      Real.rpow_add hp, Real.rpow_neg_one]
    field_simp
  · have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1+β) < -1) zero_lt_one
    refine (hi.integrable.const_mul (56:ℝ)).congr <| ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro z hz
    rw [weight, min_eq_left (show 1 < z from hz).le, mul_one]

private theorem e_int : Integrable (fun t : ℝ => 24 * Real.exp (-|t|)) := by
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    simp only [abs_of_nonpos ht, neg_neg]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only [abs_of_pos ht]

/-- For every strictly supercritical power the pole satisfies the
domination and joint integrability hypotheses for the heat variation. -/
theorem heat_regular {β : ℝ} (hb : 0 < β) (hu : β < 1) : HeatRegular β V := by
  have hi := w_int hb hu
  have hder : ∀ z t, deriv (V z) t = -8 * (1+z) * Real.exp t ^ 2 / D z t ^ 3 :=
    fun z t => (dh z t).deriv
  have hj : ∀ z, 0 < z → ∀ t, weight β z / D 0 t ≤ weight β z :=
    fun _ hz t => div_le_self (wpos β hz).le (low t)
  constructor
  · intro z t hz
    have hp := D_pos z t
    unfold V
    positivity
  · exact fun z _ t => (dh z t).differentiableAt
  · intro t
    refine Integrable.mono' hi.integrable ?_ <| ae_restrict_of_forall_mem measurableSet_Ioi ?_
    · apply Measurable.aestronglyMeasurable
      unfold jump V D
      fun_prop
    · intro z hz
      rw [Real.norm_eq_abs]
      exact (gap_weight β hz t).1.trans (hj z hz t)
  · intro t
    apply Measurable.aestronglyMeasurable
    simp only [dj, hder, D]
    fun_prop
  · intro t
    refine ⟨univ, weight β, univ_mem, hi, ?_⟩
    intro z hz u _
    rw [Real.norm_eq_abs]
    exact (gap_weight β hz u).2.trans (hj z hz u)
  · refine Integrable.mono' (hi.integrable.mul_prod e_int) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      change Measurable (fun p : ℝ × ℝ => lin (V 0) (jump β V p.1) p.2)
      simp only [lin, dj, hder, jump, V, D]
      fun_prop
    · have ha : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0:ℝ))).prod volume, 0 < p.1 := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
        exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hz => Eventually.of_forall fun _ => hz
      exact ha.mono fun p hp => product_bound β hp p.2

end DSQG.Fisher.Pole
