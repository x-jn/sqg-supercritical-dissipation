/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Defs
public import Sqg.Examples
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Two fixed conjugate pairs in the unit shear estimate

The initial scalar is 2m cos(x) + 2d cos(2y). The horizontal fundamental
drops out of the weighted tail energy. Its contribution to the smallness
test is through the linear shear term.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear

variable {β ν m d h : ℝ}

lemma waves_even (m d : ℝ) : evenLines (twoWaves m d) := by
  intro k hk
  have h₀ : k.2 ≠ 0 := by
    intro hz
    exact hk (by rw [hz]; exact dvd_zero _)
  have h₂ : |k.2| ≠ 2 := by
    intro he
    apply hk
    rcases eq_or_eq_neg_of_abs_eq he with hp | hp <;> simp [hp]
  simp [twoWaves, crossWaves, h₀, h₂]

lemma waves_energy (h m d : ℝ) : H h (twoWaves m d) = 64 * d^2 := by
  let s : Finset Mode := {(0, 2), (0, -2)}
  have hzero (k : Mode) (hk : k ∉ s) : w h k * ‖twoWaves m d k‖^2 = 0 := by
    rcases k with ⟨i,j⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    by_cases hx : |i| = 1 ∧ j = 0
    · rcases hx with ⟨hi,rfl⟩
      rcases eq_or_eq_neg_of_abs_eq hi with rfl | rfl <;> norm_num [w, gap, radius]
    have hy : ¬ (i = 0 ∧ |j| = 2) := by
      rintro ⟨hi,hj⟩
      rcases eq_or_eq_neg_of_abs_eq hj with h' | h'
      · exact hk (.inl ⟨hi,h'⟩)
      · exact hk (.inr ⟨hi,h'⟩)
    simp only [twoWaves, crossWaves, hx, hy, ↓reduceIte]
    simp
  unfold H energy
  rw [tsum_eq_sum hzero]
  norm_num [s, w, gap, rho, max_def, radius, twoWaves, crossWaves,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- A separate budget for each wave suffices, uniformly in the exponent. -/
theorem waves_allowed (hh : 0 < h) (ht : h ≤ 1/4) (hm : 0 < m) (hd : |d| ≤ m)
    (hmh : 2^30 * m * h * h^β ≤ ν) (hdh : 2^30 * |d| * h^β ≤ ν * h * Real.sqrt h) :
    evenLines (twoWaves m d) ∧ H h (twoWaves m d) = 64*d^2 ∧
      allowed β ν h (2*m) 0 (twoWaves m d) := by
  refine ⟨waves_even m d, waves_energy h m d, hh, ht, by positivity, le_rfl, ?_, ?_⟩
  · rw [twoWaves, CrossWaves.mass_eq m d le_rfl]
    have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hd'
    linarith only [hd']
  have hn : 0 ≤ ν := (by positivity : 0 ≤ 2^30 * m * h * h^β).trans hmh
  have hd' : 2^30 * (alpha β h * |d| / Real.sqrt h) ≤ ν := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hh), alpha, div_mul_eq_mul_div,
      ← mul_div_assoc, div_le_iff₀ hh]
    linarith only [hdh]
  have hs : Real.sqrt (64*d^2) = 8 * |d| := by
    rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs]
  rw [cost, lin, zero_mul, add_zero, waves_energy, hs]
  calc
    _ = (2^30 * m * h * h^β) / 32 + (2^30 * (alpha β h * |d| / Real.sqrt h)) / 8 := by
      ring
    _ ≤ ν := by linarith only [hn, hmh, hd']

/-- Both budgets are attained on a one-parameter family with positive amplitudes. -/
theorem waves_ray (hn : 0 < ν) (hh : 0 < h) (ht : h ≤ 1/4) :
    let m := ν / (2^30 * h * h^β)
    let d := m * h^2 * Real.sqrt h
    0 < m ∧ 0 < d ∧ evenLines (twoWaves m d) ∧ allowed β ν h (2*m) 0 (twoWaves m d) := by
  let m := ν / (2^30 * h * h^β)
  let d := m * h^2 * Real.sqrt h
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 < d := by unfold d; positivity
  have ht' : h ≤ 1 := by linarith only [ht]
  have hle : |d| ≤ m := by
    rw [abs_of_pos hd]
    have hs : Real.sqrt h ≤ 1 := (Real.sqrt_le_sqrt ht').trans_eq Real.sqrt_one
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ m * h^2) hs).trans
      (mul_le_of_le_one_right hm.le (pow_le_one₀ hh.le ht'))
  have hm' : 2^30 * m * h * h^β = ν := by
    calc
      _ = m * (2^30 * h * h^β) := by ring
      _ = ν := div_mul_cancel₀ _ (by positivity)
  have hd' : 2^30 * |d| * h^β = ν * h * Real.sqrt h := by
    rw [abs_of_pos hd, ← hm']
    unfold d
    ring
  obtain ⟨he,_,ha⟩ := waves_allowed hh ht hm hle hm'.le hd'.le
  exact ⟨hm,hd,he,ha⟩

/-- Quantitative separation from tests charging both the mass and N⁴ times
the excess to one squared budget. At every N, at least one charge is
at least h^(β/2−2) / 2^60 times the nominal squared budget. -/
theorem waves_separation {N : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ)
    (hh : 0 < h) (hN : 0 < N) :
    let m := ν / (2^30 * h * h^β)
    let d := m * h^2 * Real.sqrt h
    (ν * N^β)^2 * (Real.sqrt h)^β ≤
      2^60 * h^2 * max (mass (twoWaves m d)) (N^4 * excess (twoWaves m d)) := by
  let m := ν / (2^30 * h * h^β)
  let d := m * h^2 * Real.sqrt h
  change _ ≤ 2^60 * h^2 * max (mass (twoWaves m d)) (N^4 * excess (twoWaves m d))
  let z := (N*h)^2 * Real.sqrt h
  have hz : 0 < z := by unfold z; positivity
  have hzβ : z^β = ((N*h)^β)^2 * (Real.sqrt h)^β := by
    unfold z
    rw [Real.mul_rpow (sq_nonneg _) (Real.sqrt_nonneg _),
      ← Real.rpow_natCast_mul (mul_nonneg hN.le hh.le),
      ← Real.rpow_mul_natCast (mul_nonneg hN.le hh.le), mul_comm (↑(2:ℕ) : ℝ) β]
  have he : m * (2^30 * h * h^β) = ν := div_mul_cancel₀ _ (by positivity)
  have hcost : ν * N^β = m * (2^30 * h) * (N*h)^β := by
    rw [Real.mul_rpow hN.le hh.le, ← he]
    ring
  calc
    _ = 2^60 * h^2 * (m^2 * z^β) := by rw [hcost,hzβ]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_or_gt z 1 with hlo | hhi
      · refine (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one hz.le hlo hb.le)).trans
          (le_trans ?_ (le_max_left _ _))
        rw [twoWaves, CrossWaves.mass_eq m d le_rfl]
        linarith only [sq_nonneg m, sq_nonneg d]
      · have hpow : z^β ≤ z^2 :=
          (Real.rpow_le_rpow_of_exponent_le hhi.le (hu.trans
            (by norm_num : (1:ℝ) ≤ ↑(2:ℕ)))).trans_eq (Real.rpow_natCast _ 2)
        refine (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)).trans
          (le_trans (le_of_eq ?_) (le_max_right _ _))
        rw [twoWaves, CrossWaves.excess_eq m d le_rfl]
        unfold z d
        norm_num
        ring

end DSQG.Shear
