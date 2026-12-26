/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Static
public import Sqg.Power.Flux
public import Sqg.Power.SumKernel

/-!
# An endpoint clock for the truncated Hamiltonian

The spatial cutoff in the dissipative term is M^(5−β)/B where B bounds the
terminal truncated Hamiltonian. Its β power is no larger than √(M^β B)
precisely when B is at least M to the exponent defined below.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Rayleigh

variable {a b g : Field} {β ν M B : ℝ}

/-- Power of the cutoff in the reciprocal spectrum test.
It equals 9/4 at dissipation exponent 3/4. -/
def exponent (β : ℝ) := ((5-β)*β - β/2)/(β+1/2)

theorem exponent_range (hb : 0 < β) (hu : β ≤ 1) :
    0 ≤ exponent β ∧ exponent β ≤ 4-β := by
  have hp : 0 < β+1/2 := by positivity
  unfold exponent
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith only [hb,hu,mul_le_mul_of_nonneg_right hu hb.le]

theorem residual_power (hb : 0 < β) :
    4-β-exponent β = (2-β)/(β+1/2) := by
  have hp : 0 < β+1/2 := by positivity
  unfold exponent
  field_simp
  ring

def budget (β M : ℝ) (b : Field) := M^(exponent β) + Power.U β M b

def coefficient (β ν : ℝ) (a : Field) := 2048 * (128 / Power.gap β) + 2*ν*(2+mass a)

def clock (β ν M : ℝ) (a b : Field) :=
  coefficient β ν a * Real.sqrt (M^β * budget β M b)

theorem coefficient_ge (hn : 0 < ν) (β : ℝ) (a : Field) :
    2048 * (128 / Power.gap β) ≤ coefficient β ν a :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (by norm_num) (mass_nonneg _)))

theorem coefficient_pos (hb : 0 < β) (hn : 0 < ν) (a : Field) : 0 < coefficient β ν a := by
  have hg := Power.gap_pos hb
  exact lt_of_lt_of_le (by positivity) (coefficient_ge hn β a)

theorem budget_one (hb : 0 < β) (hu : β ≤ 1) (hM : 1 ≤ M) (b : Field) :
    1 ≤ budget β M b :=
  (Real.one_le_rpow hM (exponent_range hb hu).1).trans
    (le_add_of_nonneg_right (Power.U_nonneg β hM _))

theorem budget_pos (β : ℝ) (hM : 1 ≤ M) (b : Field) : 0 < budget β M b :=
  add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)
    (Power.U_nonneg β hM _)

theorem clock_pos (hb : 0 < β) (hn : 0 < ν) (hM : 1 ≤ M) (a b : Field) : 0 < clock β ν M a b :=
  mul_pos (coefficient_pos hb hn a)
    (Real.sqrt_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)
      (budget_pos β hM b)))

def high (β M : ℝ) := M * M^(4-β)

theorem high_pos (β : ℝ) (hM : 0 < M) : 0 < high β M := by unfold high; positivity

theorem high_pow (β : ℝ) (hM : 0 < M) : (high β M)^β = M^((5-β)*β) := by
  have h : high β M = M^(5-β) := by
    rw [show 5-β = 1+(4-β) by ring,Real.rpow_add hM,Real.rpow_one]
    rfl
  rw [h,← Real.rpow_mul hM.le]

theorem sqrt_pow (β : ℝ) (hM : 0 < M) : Real.sqrt (M^β) = M^(β/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hM.le,show β*(1/2) = β/2 by ring]

private theorem compare_rate (hb : 0 < β) (hM : 0 < M) (hB : 0 < B)
    (h : M^(exponent β) ≤ B) :
    (high β M/B)^β ≤ Real.sqrt (M^β*B) := by
  have hp : exponent β * (β+1/2) = (5-β)*β-β/2 :=
    div_mul_cancel₀ _ (show β+1/2 ≠ 0 by positivity)
  rw [Real.div_rpow (high_pos β hM).le hB.le,high_pow β hM,
      div_le_iff₀ (Real.rpow_pos_of_pos hB _),Real.sqrt_mul (Real.rpow_nonneg hM.le _),
      sqrt_pow β hM,Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hB,add_comm (1/2:ℝ) β]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Real.rpow_nonneg hM.le _) h (by positivity : 0 ≤ β+1/2)) (Real.rpow_nonneg hM.le (β/2)))
  rw [← Real.rpow_mul hM.le,hp,← Real.rpow_add hM,add_sub_cancel]

private theorem compare_powers {r R : ℝ} (hu : β ≤ 1) (hR : 0 < R) (hr : R ≤ r) :
    r^β * R ≤ R^β * r := by
  have hr' := hR.trans_le hr
  have h := Real.rpow_le_rpow hR.le hr (sub_nonneg.mpr hu)
  calc
    _ = r^β * (R^β * R^(1-β)) := by rw [← Real.rpow_add hR,add_sub_cancel,Real.rpow_one]
    _ ≤ r^β * (R^β * r^(1-β)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hr'.le _)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hr',add_sub_cancel,Real.rpow_one]

private theorem high_cap (hu : β ≤ 1) (hM : 0 < M) (k : Mode) :
    M * Power.v β M k * radius k ≤ high β M := by
  calc
    _ ≤ M * Power.v β M k * max (radius k) M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hM.le (Power.v_nonneg β hM.le _))
    _ = M * Power.w β M k := by
      rw [mul_assoc,Power.v,div_mul_cancel₀ _ (hM.trans_le (le_max_right (radius k) M)).ne']
    _ ≤ high β M := mul_le_mul_of_nonneg_left (Power.Sum.wcap hu hM k) hM.le

theorem loss_upper (hg : Rapid g) (hb : 0 < β) (hu : β ≤ 1)
    (hM : 1 ≤ M) (hB : 0 < B) :
    M * Power.G β M g ≤ (high β M / B)^β * (Power.U β M g + B * mass g) := by
  let R := high β M / B
  have hp := zero_lt_one.trans_le hM
  have hhigh := high_pos β hp
  have hR : 0 < R := by unfold R; positivity
  have hR' := Real.rpow_pos_of_pos hR β
  refine hasSum_le ?_ ((Power.G_series hg hb hu hM).hasSum.mul_left M)
    ((((Power.Z_series hg hb hu hM).hasSum.mul_left M).add ((mass_sum hg).mul_left B)).mul_left (R^β))
  intro k
  have hv := Power.v_nonneg β hp.le k
  rcases le_total (radius k) R with h | h
  · have h' := Real.rpow_le_rpow (radius_nonneg k) h hb.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ B * ‖g k‖^2)) hR'.le)
    linarith only [mul_le_mul_of_nonneg_left h'
      (show 0 ≤ M*Power.v β M k*‖g k‖^2 by positivity)]
  · have hh : M * Power.v β M k * radius k^β ≤ R^β * B := by
      apply (mul_le_mul_iff_left₀ hR).mp
      calc
        _ = M * Power.v β M k * (radius k^β * R) := by ring
        _ ≤ M * Power.v β M k * (R^β * radius k) :=
          mul_le_mul_of_nonneg_left (compare_powers hu hR h) (by positivity)
        _ = R^β * (M * Power.v β M k * radius k) := by ring
        _ ≤ R^β * high β M := mul_le_mul_of_nonneg_left (high_cap hu hp k) hR'.le
        _ = _ := by rw [mul_assoc,show B*R = high β M by unfold R; field_simp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity : 0 ≤ M * (Power.v β M k * ‖g k‖^2))) hR'.le)
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖g k‖)]

private theorem grad_upper (hg : Rapid g) (hb : 0 < β) (hu : β ≤ 1) (hM : 1 ≤ M)
    (h : Power.U β M g ≤ 2*B) :
    grad M g ≤ 128 / Power.gap β * Real.sqrt (M^β*B) := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) β
  have hB : 0 ≤ B := by linarith only [h,Power.U_nonneg β hM g]
  have h' : M^β * Power.U β M g ≤ 4*(M^β*B) := by
    linarith only [mul_le_mul_of_nonneg_left h hp.le,mul_nonneg hp.le hB]
  have he : Real.sqrt (4*(M^β*B)) = 2 * Real.sqrt (M^β*B) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hx := Power.gap_pos hb
  refine (Power.grad_bound hb hu hM hg).trans ?_
  exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h').trans_eq he)
    (by positivity : 0 ≤ 64 / Power.gap β)).trans_eq (by ring)

theorem grad_le_clock (hg : Rapid g) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M)
    (h : Power.U β M g ≤ 2 * budget β M b) :
    grad M g ≤ clock β ν M a b := by
  have hx := Power.gap_pos hb
  exact (grad_upper hg hb hu hM h).trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (by positivity : 0 ≤ 128 / Power.gap β)
      (by norm_num : (1:ℝ) ≤ 2048)).trans (coefficient_ge hn β a)) (Real.sqrt_nonneg _))

theorem lower_slope (hg : Datum g) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hM : 1 ≤ M) (hm : mass g ≤ mass a) (h : Power.U β M g ≤ 2 * budget β M b) :
    -(clock β ν M a b * budget β M b) ≤
      M * (2 * (F (Power.v β M) g - ν * Power.G β M g)) := by
  let B := budget β M b
  let A := Real.sqrt (M^β * B)
  have hp := zero_lt_one.trans_le hM
  have hB : 0 < B := budget_pos β hM b
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hx := Power.gap_pos hb
  have hgrad : grad M g ≤ 128 / Power.gap β * A := grad_upper hg.2 hb hu hM h
  have hf : -(512 * grad M g * Power.Z β M g) ≤ F (Power.v β M) g :=
    (abs_le.mp (Power.flux_bound hb hu hM (Or.inr rfl) hg)).1
  have hf' : -(512 * (128 / Power.gap β * A) * (2*B)) ≤ M * F (Power.v β M) g := by
    have hprod := mul_le_mul hgrad h (Power.U_nonneg β hM g) (by positivity)
    unfold Power.U at hprod
    linarith only [mul_le_mul_of_nonneg_left hf hp.le,hprod]
  have hrate : (high β M/B)^β ≤ A :=
    compare_rate hb hp hB (le_add_of_nonneg_right (Power.U_nonneg β hM _))
  have hg' : M * Power.G β M g ≤ A * (2*B + B * mass a) :=
    (loss_upper hg.2 hb hu hM hB).trans (mul_le_mul hrate
      (add_le_add h (mul_le_mul_of_nonneg_left hm hB.le))
      (add_nonneg (Power.U_nonneg β hM _) (mul_nonneg hB.le (mass_nonneg _))) hA)
  change -(coefficient β ν a * A * B) ≤ _
  unfold coefficient
  linarith only [hf',mul_le_mul_of_nonneg_left hg' hn.le]

end DSQG.Cascade.Defect
