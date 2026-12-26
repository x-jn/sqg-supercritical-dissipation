/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Threshold
public import Sqg.Endpoint.Geometry
public import Sqg.Examples.Data
import Mathlib.Tactic.FieldSimp

/-!
# A Fourier mode at the critical amplitude

The envelope bound holds at every real radius R ≥ 1, including all dyadic
radii. At the amplitude scale it is saturated within a fixed numerical factor.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.Waves

variable {β B m L R x y : ℝ} {n : ℤ}

/-- The coefficient of the second cosine, divided by two. -/
def height (β B x : ℝ) : ℝ := B * x^β / (8*x^2)

/-- Fourier coefficients of 2m cos(x₁) + 2 height(β,B,n) cos(nx₂). -/
def wave (β B m : ℝ) (n : ℤ) : Field := crossWaves n m (height β B n)

theorem height_pos (hB : 0 < B) (hx : 0 < x) : 0 < height β B x := by
  unfold height
  positivity

theorem height_eq (β B : ℝ) (hx : 0 < x) : height β B x = B/8 * x^(β-2) := by
  rw [height, Real.rpow_sub hx]
  norm_num
  ring

theorem height_anti (hu : β ≤ 1) (hB : 0 < B) (hx : 0 < x) (hxy : x ≤ y) :
    height β B y ≤ height β B x := by
  rw [height_eq β B hx, height_eq β B (hx.trans_le hxy)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
    (by positivity)

theorem height_le (hu : β ≤ 1) (hB : 0 < B) (hx : 1 ≤ x) (hm : 0 < m)
    (hxm : B / m ≤ x) : height β B x ≤ m := by
  have hp := zero_lt_one.trans_le hx
  have hm' := (div_le_iff₀ hm).mp hxm
  rw [height, div_le_iff₀ (by positivity)]
  have h := (Real.rpow_le_rpow_of_exponent_le hx hu).trans_eq (Real.rpow_one x)
  linarith only [mul_le_mul_of_nonneg_left h hB.le, mul_le_mul_of_nonneg_right hm' hp.le,
    show 0 ≤ m * x^2 by positivity]

theorem height_scale (β B : ℝ) (hx : 0 < x) :
    8 * x^5 * height β B x = B * x^3 * x^β := by
  rw [height]
  field_simp

theorem datum (β B m : ℝ) (hn : 2 ≤ n) : Datum (wave β B m n) :=
  CrossWaves.datum _ _ hn

theorem mass_eq (β B m : ℝ) (hn : 2 ≤ n) :
    mass (wave β B m n) = 2*m^2 + 2*(height β B n)^2 :=
  CrossWaves.mass_eq _ _ hn

theorem excess_eq (β B m : ℝ) (hn : 2 ≤ n) :
    excess (wave β B m n) = 2*(1 - (n : ℝ)⁻¹)*(height β B n)^2 :=
  CrossWaves.excess_eq _ _ hn

theorem excess_bounds (β B m : ℝ) (hn : 2 ≤ n) :
    (height β B n)^2 ≤ excess (wave β B m n) ∧
      excess (wave β B m n) ≤ 2*(height β B n)^2 := by
  have hk : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hk
  norm_num at h
  rw [excess_eq β B m hn]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (height β B n))]
  · exact mul_le_mul_of_nonneg_right
      (by linarith only [inv_nonneg.mpr hp.le]) (sq_nonneg _)

private theorem axis_cap (hn : 2 ≤ n) (hR : 1 ≤ R) :
    cap R (0, n) = (min (n : ℝ) R)^5 - 1 := by
  have hk : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  have hr : radius (0, n) = n := by simp [radius, Real.sqrt_sq (zero_le_one.trans hk)]
  rw [cap, hr, max_eq_right (le_min hk hR)]

/-- The cap erases the entire first shell. Only the vertical pair contributes. -/
theorem Y_eq (β B m : ℝ) (hn : 2 ≤ n) (hR : 1 ≤ R) :
    Y R (wave β B m n) = 2 * ((min (n : ℝ) R)^5 - 1)^2 * (height β B n)^2 := by
  let s : Finset Mode := {(0,n),(0,-n)}
  unfold Y energy
  rw [tsum_eq_sum (s := s)]
  · have hneg : cap R (0,-n) = cap R (0,n) := by
      have hr : radius (0,-n) = radius (0,n) := by simpa using radius_neg (0,n)
      rw [cap, cap, hr]
    have hne : (0, n) ∉ ({(0,-n)} : Finset Mode) := by simp [show n ≠ -n by omega]
    unfold s
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hw : wave β B m n (0,-n) = (height β B n : ℂ) := by
      simp [wave, crossWaves, abs_of_nonneg (by omega : 0 ≤ n)]
    have hw' : wave β B m n (0,n) = (height β B n : ℂ) := CrossWaves.second _ _ hn
    simp only [hw, hw', hneg, axis_cap hn hR, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · rintro ⟨i,j⟩ hk
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    have hy : ¬(i = 0 ∧ |j| = n) := by
      rintro ⟨hi, hj⟩
      rcases eq_or_eq_neg_of_abs_eq hj with h | h
      · exact hk (.inl ⟨hi,h⟩)
      · exact hk (.inr ⟨hi,h⟩)
    by_cases hx : |i| = 1 ∧ j = 0
    · obtain ⟨hi, rfl⟩ := hx
      have hc : cap R (i,0) = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> subst i <;>
          norm_num [cap, radius, min_eq_left hR]
      simp [hc]
    · simp [wave, crossWaves, hy, hx]

/-- A uniform strict gap at all scales, including radii far above the excited mode. -/
theorem Y_bound (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) (m : ℝ)
    (hn : 2 ≤ n) (hR : 1 ≤ R) : 32 * Y R (wave β B m n) ≤ level β B R := by
  let x := min (n : ℝ) R
  have hx : 1 ≤ x := le_min (by exact_mod_cast (by omega : (1 : ℤ) ≤ n)) hR
  have hx0 := zero_lt_one.trans_le hx
  have hxn : x ≤ n := min_le_left _ _
  have hxr : x ≤ R := min_le_right _ _
  have hd := height_pos (β := β) hB (hx0.trans_le hxn)
  have hcap := sub_nonneg.mpr (one_le_pow₀ (n := 5) hx)
  have h : 8 * (x^5 - 1) * height β B n ≤ B * R^3 * R^β := by
    calc
      _ ≤ 8 * x^5 * height β B x :=
        mul_le_mul (by linarith) (height_anti hu hB hx0 hxn) hd.le (by positivity)
      _ = B * x^3 * x^β := height_scale _ _ hx0
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxr _) hB.le)
        (Real.rpow_le_rpow hx0.le hxr hb.le) (by positivity)
        (mul_nonneg hB.le (pow_nonneg (zero_le_one.trans hR) _))
  rw [Y_eq β B m hn hR, level]
  exact (show 32 * (2 * (x^5 - 1)^2 * height β B n ^ 2) =
    (8 * (x^5 - 1) * height β B n)^2 by ring).trans_le
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hcap) hd.le) h 2)

/-- The bound has the critical power even when the second frequency tends to infinity. -/
theorem Y_lower (β : ℝ) (hB : 0 < B) (m : ℝ) (hn : 2 ≤ n) :
    level β B n ≤ 128 * Y n (wave β B m n) := by
  have hk : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by linarith
  have hp := zero_lt_one.trans_le h1
  have h5 : (2:ℝ) ≤ (n:ℝ)^5 := hk.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 5))
  have hd := height_pos (β := β) hB hp
  rw [Y_eq β B m hn h1, min_self, level, ← height_scale β B hp]
  have hc : (n : ℝ)^5 ≤ 2 * ((n : ℝ)^5 - 1) := by linarith
  have h := pow_le_pow_left₀ (pow_nonneg hp.le 5) hc 2
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (height β B n))]

end DSQG.Endpoint.Waves
