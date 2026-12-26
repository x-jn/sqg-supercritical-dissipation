/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.ExampleData
import Mathlib.Tactic.FieldSimp

/-!
# Critical examples with uniform parameters and unbounded fifth moments

For fixed viscosity and reference scale, the definition bounds the mass.
The threshold B can be fixed before choosing the first-shell amplitude.
After that choice, the same L works for an unbounded sequence of frequencies.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint

variable {β ν B L m M H : ℝ} {n : ℤ}

theorem Admissible.mass_cap {a : Field} (ha : Admissible β ν B L a) :
    mass a ≤ (ν * L^β / 655360)^2 := by
  have h : Real.sqrt (mass a) ≤ ν * L^β / 655360 := by linarith only [ha.2.2.2.1]
  exact (Real.sqrt_le_iff.mp h).2

namespace Waves

theorem excess_cost (hu : β ≤ 1) (hB : 0 < B) (hL : 1 ≤ L)
    (m : ℝ) (hn : 2 ≤ n) (hl : L ≤ n) :
    32 * L^4 * excess (wave β B m n) ≤ (B * L^β)^2 := by
  have hp := zero_lt_one.trans_le hL
  have hd := height_pos (β := β) hB (hp.trans_le hl)
  have h := height_anti hu hB hp hl
  change height β B n ≤ B * L^β / (8*L^2) at h
  rw [le_div_iff₀ (by positivity)] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  linarith only [hs, mul_le_mul_of_nonneg_left (excess_bounds β B m hn).2
    (pow_nonneg hp.le 4)]

theorem admissible (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) (hL : 1 ≤ L)
    (hs : 65536 * (factor β * B) ≤ ν) (hm : 0 < m) (hc : 65536 * (20*m) ≤ ν * L^β)
    (hn : 2 ≤ n) (hl : L ≤ n) (hw : B / m ≤ n) :
    Admissible β ν B L (wave β B m n) := by
  have h1 := hL.trans hl
  have hd := height_pos (β := β) hB (zero_lt_one.trans_le h1)
  refine ⟨hB, hL, hs, ?_, ?_, fun j => ?_⟩
  · have h : Real.sqrt (mass (wave β B m n)) ≤ 2*m := by
      rw [Real.sqrt_le_iff, mass_eq β B m hn]
      refine ⟨by positivity, ?_⟩
      linarith only [pow_le_pow_left₀ hd.le (height_le hu hB h1 hm hw) 2]
    linarith only [h, hc]
  · linarith only [excess_cost hu hB hL m hn hl, sq_nonneg (B * L^β)]
  · linarith only [Y_bound hb hu hB m hn (scale_ge j),
      level_pos (β := β) hB (zero_lt_one.trans_le (scale_ge j))]

/-- The excess in the fifth Sobolev moment is carried by the second cosine. -/
theorem sob_large (hb : 0 < β) (hB : 0 < B) (m : ℝ) (hn : 2 ≤ n)
    (hH : 0 < H) (hk : 8 * H / B < n) :
    2048 * m^2 + H^2 < sob 5 (wave β B m n) := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  have hp := zero_lt_one.trans_le h1
  have hd := height_pos (β := β) hB hp
  have hg : 8*H < B * (n : ℝ)^3 * (n : ℝ)^β := by
    have h3 : (n : ℝ) ≤ (n : ℝ)^3 :=
      by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
    exact ((div_lt_iff₀ hB).mp hk).trans_le
      ((mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left h3 hB.le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hb.le))))
  rw [← height_scale β B hp] at hg
  have hh : H < (1 + (n : ℝ))^5 * height β B n := by
    have h5 := pow_le_pow_left₀ hp.le (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) 5
    linarith only [hg, mul_le_mul_of_nonneg_right h5 hd.le]
  have h2 := (sq_lt_sq₀ hH.le (hH.trans hh).le).mpr hh
  rw [wave, CrossWaves.sob_eq _ _ hn]
  linarith only [h2, sq_nonneg H]

theorem nonzero_adv (β : ℝ) (hB : 0 < B) (hm : 0 < m) (hn : 2 ≤ n) :
    adv (wave β B m n) (wave β B m n) (1,n) ≠ 0 := by
  have h1 : 1 < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  have hd := height_pos (β := β) hB (zero_lt_one.trans h1)
  rw [wave, CrossWaves.adv_eq _ _ hn]
  exact Complex.ofReal_ne_zero.mpr
    (mul_pos (mul_pos (sub_pos.mpr h1) hm) hd).ne'

theorem frequency (L B m H : ℝ) :
    ∃ n : ℤ, 2 ≤ n ∧ L ≤ n ∧ B / m ≤ n ∧ H < n ∧ 8 * H / B < n ∧
      ∃ j : ℕ, (n : ℝ) = scale j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (max 2 (max L (max (B/m) (max H (8*H/B)))))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨h2, h⟩ := max_lt_iff.mp hj
  obtain ⟨hl, h⟩ := max_lt_iff.mp h
  obtain ⟨hw, h⟩ := max_lt_iff.mp h
  obtain ⟨hh, hk⟩ := max_lt_iff.mp h
  refine ⟨(2:ℤ)^j, ?_, ?_, ?_, ?_, ?_, j, ?_⟩
  · exact_mod_cast h2.le
  · simpa using hl.le
  · simpa using hw.le
  · simpa using hh
  · simpa using hk
  · simp [scale]

/-- Once the amplitude m and scales B,L are set, no fifth moment bound
can be inferred from admissibility. -/
theorem unbounded_sob (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) (hL : 1 ≤ L)
    (hs : 65536 * (factor β * B) ≤ ν) (hm : 0 < m) (hc : 65536 * (20*m) ≤ ν * L^β)
    (hH : 0 < H) :
    ∃ n : ℤ, 2 ≤ n ∧ H < n ∧ (∃ j : ℕ, (n : ℝ) = scale j) ∧
      Datum (wave β B m n) ∧ Admissible β ν B L (wave β B m n) ∧
      2048*m^2 + H^2 < sob 5 (wave β B m n) ∧
      level β B n ≤ 128 * Y n (wave β B m n) ∧
      adv (wave β B m n) (wave β B m n) (1,n) ≠ 0 := by
  obtain ⟨n,hn,hl,hw,hh,hk,hj⟩ := frequency L B m H
  exact ⟨n,hn,hh,hj,datum _ _ _ hn,admissible hb hu hB hL hs hm hc hn hl hw,
    sob_large hb hB m hn hH hk,Y_lower β hB m hn,nonzero_adv β hB hm hn⟩

theorem choose_B (hb : 0 < β) (hν : 0 < ν) :
    ∃ B : ℝ, 0 < B ∧ 65536 * (factor β * B) ≤ ν := by
  have hp : 0 < factor β :=
    div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb))
  refine ⟨ν / (65536 * factor β), by positivity, ?_⟩
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

theorem choose_L (hb : 0 < β) (hν : 0 < ν) (hm : 0 < m) :
    ∃ L : ℝ, 1 ≤ L ∧ 65536 * (30*m) ≤ ν * L^β := by
  let x := 65536 * (30*m) / ν
  have hx : 0 < x := by unfold x; positivity
  refine ⟨max 1 (x^β⁻¹), le_max_left _ _, ?_⟩
  rw [mul_comm ν, ← div_le_iff₀ hν]
  exact (Real.rpow_inv_rpow hx.le hb.ne').symm.trans_le
    (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hb.le)

end Waves

/-- Fix B before the mass threshold. The first-shell amplitude m and L
are then fixed before the fifth-moment threshold is specified. -/
theorem large_examples (hb : 0 < β) (hu : β ≤ 1) (hν : 0 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ m L : ℝ, M < m ∧ 1 ≤ L ∧
      ∀ H : ℝ, 0 < H → ∃ n : ℤ, 2 ≤ n ∧ H < n ∧
        Datum (Waves.wave β B m n) ∧ Admissible β ν B L (Waves.wave β B m n) ∧
        M^2 < mass (Waves.wave β B m n) ∧
        2048*m^2 + H^2 < sob 5 (Waves.wave β B m n) ∧
        adv (Waves.wave β B m n) (Waves.wave β B m n) (1,n) ≠ 0 := by
  obtain ⟨B,hB,hs⟩ := Waves.choose_B hb hν
  refine ⟨B,hB,fun M hM => ?_⟩
  let m := M + 1
  have hMm : M < m := lt_add_one _
  have hm := hM.trans hMm
  obtain ⟨L,hL,hc⟩ := Waves.choose_L hb hν hm
  refine ⟨m,L,hMm,hL,fun H hH => ?_⟩
  obtain ⟨n,hn,hh,_,ha,hi,hy,_,ht⟩ := Waves.unbounded_sob hb hu hB hL hs hm
    (by linarith only [hc,hm]) hH
  refine ⟨n,hn,hh,ha,hi,?_,hy,ht⟩
  rw [Waves.mass_eq β B m hn]
  linarith only [(sq_lt_sq₀ hM.le hm.le).mpr hMm, sq_nonneg m,
    sq_nonneg (Waves.height β B n)]

end DSQG.Endpoint
