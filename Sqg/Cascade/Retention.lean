/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Concentration
public import Sqg.Cascade.Quotient
public import Sqg.Cascade.Split

/-! # Persistence from a single time of bounded normalized moments -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade
open Set
open Endpoint (scale scale_ge)

def multiplier (β L : ℝ) : ℝ := Real.exp (1 + 1024 * (2*L * Real.exp 1)^β)

variable {β ν M R L S T t c : ℝ} {a : Field} {f : History}

private theorem exp_cost (hb : 0 < β) (hn : 0 < ν) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hS : 0 < S) {A : ℝ} (ht : A*S ≤ 1/8) (hs : ν * R^β * S ≤ 512) :
    Real.exp ((A + 2 * ν * (2*L*R * Real.exp (2*A*S)) ^ β) * S) ≤ multiplier β L := by
  have hp := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hL
  have hlt : (2*L*R * Real.exp (2*A*S)) ^ β ≤ (2*L * Real.exp 1)^β * R^β := by
    rw [← Real.mul_rpow (by positivity) hp.le, mul_right_comm (2*L) R]
    gcongr
    linarith only [ht]
  apply Real.exp_le_exp.mpr
  linarith only [ht,mul_le_mul_of_nonneg_right hlt (mul_pos hn hS).le,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2*L * Real.exp 1)^β)]

theorem retain (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hm : 0 < M)
    (hy : Y R a ≤ M * normScale β R)
    (hi : Y R a ≤ 2*L*R * Z R a)
    (ht : cost M * R^β * S ≤ 1/8) (hs : ν * R^β * S ≤ 512) :
    Y R a ≤ 2 * L * multiplier β L * (R * Z R (f S)) := by
  have hp := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hL
  have hC : R ≤ 2*L*R :=
    le_mul_of_one_le_left hp.le (by linarith only [hL])
  have hA := mul_pos (cost_pos hm) (Real.rpow_pos_of_pos hp β)
  have hg : ∀ t ∈ Ioo 0 S, 1024 * grad R (f t) ≤ cost M * R^β := by
    intro t h
    exact grad_control_scaled (hf.datum_at (Ioo_subset_Icc_self h)) hR β
      (moderate (hf.shorten h.1 h.2.le) hb hu hn hR hm hy
        ((mul_le_mul_of_nonneg_left h.2.le hA.le).trans ht))
  have hz := (Z_lower hf hb hu hn hR hA (hp.trans_le hC) hC hg hi).trans
    (mul_le_mul_of_nonneg_right (exp_cost hb hn hR hL hf.pos ht hs) (Z_nonneg hR _))
  exact hi.trans ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*L*R)).trans_eq
    (by ring))

theorem choose_delay (hb : 0 < β) (hn : 0 < ν) (M : ℝ) :
    ∃ m : ℕ, 4096 * cost M ≤ ν * (scale m)^β := by
  obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (4096 * cost M / ν)
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hb)
  refine ⟨m,?_⟩
  rw [mul_comm ν,← div_le_iff₀ hn,scale,← Real.rpow_natCast_mul (by norm_num),
    mul_comm (m:ℝ),Real.rpow_mul_natCast (by norm_num)]
  exact h.le

theorem choose_split (hc : 0 < c) (M : ℝ) :
    ∃ l : ℕ, 2*M ≤ (scale l)^2*c := by
  obtain ⟨l,h⟩ := pow_unbounded_of_one_lt (2*M / c) (by norm_num : (1:ℝ) < 2)
  exact ⟨l, (div_le_iff₀ hc).mp (h.le.trans (le_self_pow₀ (scale_ge l) (by decide)))⟩

theorem scale_lower (ha : Rapid a) (hb : 3/4 ≤ β) (hn : 0 < ν)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hy : capLevel β ν (L*R) / 2 < Y (L*R) a) :
    small ν / (2*L^3) * normScale β R ≤ Y R a := by
  have hp := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hL
  have hx : normScale β R ≤ normScale β (L*R) := by
    apply Real.rpow_le_rpow hp.le (le_mul_of_one_le_left hp.le hL)
    linarith only [hb]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  unfold capLevel at hy
  linarith only [hy,upscale ha hR hL,mul_le_mul_of_nonneg_left hx (small_pos hn).le]

/-- The constant does not depend on the observation time, on any high
derivative or on the dyadic index. A single good snapshot suffices. -/
theorem persistence (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) (hm : 0 < M) :
    ∃ m : ℕ, ∃ d : ℝ, 0 < d ∧
      ∀ {a f T}, FiniteMaximal β ν a f T → Good β M a → ∀ j : ℕ,
        256 ≤ ν * (scale (m+j))^β * T → ν * (scale (m+j))^β * T ≤ 512 →
        ∀ S ∈ Ioo 0 T, d * normScale β (scale j) ≤ scale j * Z (scale j) (f S) := by
  have hb0 : 0 < β := by linarith only [hb]
  obtain ⟨m,hm'⟩ := choose_delay hb0 hn M
  have hmp := zero_lt_one.trans_le (scale_ge m)
  let c := small ν / (2*(scale m)^3)
  have hc : 0 < c := div_pos (small_pos hn) (by positivity)
  obtain ⟨l,hl⟩ := choose_split hc M
  let L := scale l
  have hL : 1 ≤ L := scale_ge l
  have hP : 0 < 2 * L * multiplier β L := by unfold multiplier; positivity
  refine ⟨m,c / (2 * L * multiplier β L), div_pos hc hP,
    fun {a f T} hf hg j ht hs S hS => ?_⟩
  let R := scale j
  have hR : 1 ≤ R := scale_ge j
  have hp := zero_lt_one.trans_le hR
  have hsol := hf.2.1 S hS.1 hS.2
  have ha := (hsol.datum_at (left_mem_Icc.mpr hS.1.le)).2
  rw [hsol.initial] at ha
  have hy := initial_concentration hf hb hu hn (m+j) ht hs
  rw [scale_add] at hy hs
  have hy' : c * normScale β R ≤ Y R a := scale_lower ha hb hn hR (scale_ge m) hy
  have hhigh := hg (l+j)
  rw [scale_add] at hhigh
  have hrat := ratio_bound ha hR hL hu hm hl hy' hhigh
  have htime : ν * (scale m)^β * (R^β * S) ≤ 512 := by
    rw [Real.mul_rpow hmp.le hp.le] at hs
    refine le_trans ?_ hs
    rw [← mul_assoc, mul_assoc ν]
    exact mul_le_mul_of_nonneg_left hS.2.le (by positivity)
  have htime' : cost M * R^β * S ≤ 1/8 := by
    linarith only [htime,mul_le_mul_of_nonneg_right hm' (mul_pos (Real.rpow_pos_of_pos hp β) hS.1).le]
  have htime'' : ν * R^β * S ≤ 512 := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hn.le (Real.one_le_rpow (scale_ge m) hb0.le))
      (mul_pos (Real.rpow_pos_of_pos hp β) hS.1).le) htime
  rw [div_mul_eq_mul_div, div_le_iff₀ hP, mul_comm (scale j * _)]
  exact hy'.trans (retain hsol hb0 hu hn hR hL hm (hg j) hrat htime' htime'')

end DSQG.Cascade
