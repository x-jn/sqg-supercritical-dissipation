/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetGain
import Mathlib.Tactic.FieldSimp

/-!
# A contact obstruction with two radial derivative directions

The two-block calculation can be stated without choosing coordinates.
For the double-odd lift the base has dimension six and the vectors are
the two blockwise radial vectors. This is only a necessary condition.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

variable {n : ℕ} {β ν a c : ℝ} {H V : Upper n → ℝ}

def splitResidual (β ν c : ℝ) (H V : Upper n → ℝ) (y d₁ d₂ : Space n) : ℝ :=
  let G := boundary H y
  let g := fderiv ℝ (boundary H) y
  let f := fderiv ℝ (boundary V) y
  (1+c+g d₁-g d₂) * boundary V y + (c-G-g d₂) * f d₁ +
    (c+G+g d₁) * f d₂ + ν * fractional β V y

theorem Extension.split_gap (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (ha : 0 < a) (hn : 0 < ν) {y : Space n}
    (hp : 0 < ratio a H V y) (hm : ∀ z, ratio a H V z ≤ ratio a H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y)
    (c : ℝ) (d₁ d₂ : Space n) :
    ratio a H V y * ((1+c)*(a+boundary H y) +
      (c+a)*fderiv ℝ (boundary H) y d₁ + (c-a)*fderiv ℝ (boundary H) y d₂) <
      splitResidual β ν c H V y d₁ d₂ := by
  have hpos := mul_pos hn (h.fractional_at_contact hf hb hu ha hp hm)
  simp only [splitResidual,h.contact_derivative hf ha hm hdF hdG]
  rw [← h.den_mul_ratio hf ha y]
  linarith only [hpos]

theorem Extension.split_slope (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hn : 0 < ν) {y d₁ d₂ : Space n}
    (hp : 0 < ratio β⁻¹ H V y) (hm : ∀ z, ratio β⁻¹ H V z ≤ ratio β⁻¹ H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y)
    (he : splitResidual β ν β⁻¹ H V y d₁ d₂ ≤ 0) :
    (1+β)/2 < -fderiv ℝ (boundary H) y d₁ / (β⁻¹ + boundary H y) := by
  have hh := (h.split_gap hf hb hu (inv_pos.mpr hb) hn hp hm hdF hdG β⁻¹ d₁ d₂).trans_le he
  have hx := lt_of_mul_lt_mul_left (hh.trans_eq (mul_zero _).symm) hp.le
  rw [lt_div_iff₀ (h.den_pos hf (inv_pos.mpr hb) y)]
  rw [sub_self,zero_mul,add_zero] at hx
  field_simp at hx ⊢
  linarith only [hx]

theorem Extension.split_nonlinear_gap (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (ha : 0 < a) (hn : 0 < ν) {y : Space n}
    (hp : 0 < ratio a H V y) (hm : ∀ z, ratio a H V z ≤ ratio a H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y)
    (c : ℝ) (d₁ d₂ : Space n) :
    ratio a H V y * ((1+c + ν * (ratio a H V y)^β)*(a+boundary H y) +
      (c+a)*fderiv ℝ (boundary H) y d₁ + (c-a)*fderiv ℝ (boundary H) y d₂) <
      splitResidual β ν c H V y d₁ d₂ := by
  have hpos := mul_lt_mul_of_pos_left (h.fractional_gain hf hb hu ha hp hm) hn
  simp only [splitResidual,h.contact_derivative hf ha hm hdF hdG]
  rw [← h.den_mul_ratio hf ha y] at hpos ⊢
  linarith only [hpos]

theorem Extension.split_nonlinear_slope (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (hb : 0 < β) (hu : β < 1) (hn : 0 < ν) {y d₁ d₂ : Space n}
    (hp : 0 < ratio β⁻¹ H V y) (hm : ∀ z, ratio β⁻¹ H V z ≤ ratio β⁻¹ H V y)
    (hdF : DifferentiableAt ℝ (boundary V) y) (hdG : DifferentiableAt ℝ (boundary H) y)
    (he : splitResidual β ν β⁻¹ H V y d₁ d₂ ≤ 0) :
    (1+β+β*ν*(ratio β⁻¹ H V y)^β)/2 < -fderiv ℝ (boundary H) y d₁ / (β⁻¹ + boundary H y) := by
  have hh := (h.split_nonlinear_gap hf hb hu (inv_pos.mpr hb) hn hp hm hdF hdG β⁻¹ d₁ d₂).trans_le he
  have hx := lt_of_mul_lt_mul_left (hh.trans_eq (mul_zero _).symm) hp.le
  rw [lt_div_iff₀ (h.den_pos hf (inv_pos.mpr hb) y)]
  rw [sub_self,zero_mul,add_zero] at hx
  field_simp at hx ⊢
  linarith only [hx]

end DSQG.Profile.Sheet
