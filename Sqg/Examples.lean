/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Examples.Data
import Mathlib.Tactic.FieldSimp

/-! # Arbitrarily large data with nonzero transfer in the global basin

The family is a sum of two cosines on distinct shells. A mode that vanishes
at the initial time becomes nonzero at all sufficiently small positive times.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Filter Topology

/-- The fixed shape 2m cos(x₁) + 2d cos(2x₂). -/
abbrev twoWaves := crossWaves 2

namespace TwoWaves

variable {β ν m d : ℝ}

/-- An explicit scale that pays for the bottom-shell amplitude. -/
def scale (β ν m : ℝ) : ℝ := max 2 ((1 + 2^24 * (2*m) / ν) ^ β⁻¹)

theorem scale_ge_two : 2 ≤ scale β ν m := le_max_left _ _

theorem scale_bound (hb : 0 < β) (hn : 0 < ν) (hm : 0 < m) :
    2^24 * (2*m) ≤ ν * scale β ν m ^ β := by
  rw [mul_comm ν, ← div_le_iff₀ hn]
  have h := Real.rpow_le_rpow (by positivity)
    (le_max_right (2 : ℝ) ((1 + 2^24 * (2*m) / ν) ^ β⁻¹)) hb.le
  rw [Real.rpow_inv_rpow (by positivity) hb.ne'] at h
  exact (le_add_of_nonneg_left zero_le_one).trans h

theorem in_basin (hb : 0 < β) (hn : 0 < ν) (hm : 0 < m)
    (hd : |d| ≤ m / (scale β ν m)^2) :
    InBasin β ν (scale β ν m) (2*m) (twoWaves m d) :=
  CrossWaves.in_basin le_rfl hm (by simpa using (scale_ge_two (β := β) (ν := ν) (m := m)))
    (scale_bound hb hn hm) hd

theorem scalar_eq (m d : ℝ) (x : Point) :
    scalar (twoWaves m d) x = 2*m*Real.cos x.1 + 2*d*Real.cos (2*x.2) := by
  simpa using (CrossWaves.scalar_eq m d (n := 2) le_rfl x)

theorem adv_eq (m d : ℝ) : adv (twoWaves m d) (twoWaves m d) (1, 2) = ((m*d : ℝ) : ℂ) := by
  rw [twoWaves, CrossWaves.adv_eq m d (n := 2) le_rfl]
  norm_num

/-- The interval includes both signs of the second cosine. -/
theorem global (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hm : 0 < m)
    (hd : |d| ≤ m / (scale β ν m)^2) :
    ∃ f, Global β ν (twoWaves m d) f ∧
      ∀ t, 0 ≤ t → sob 5 (f t) ≤ (512 * (scale β ν m)^3 * (2*m))^2 :=
  global_of_basin hb hu hn (CrossWaves.datum m d le_rfl) (in_basin hb hn hm hd)

end TwoWaves

/-- There is no upper cap on the first Fourier coefficient in this
global family, even after requiring genuine generation of a new mode. -/
theorem arbitrarily_large_global {β ν M : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hM : 0 < M) :
    ∃ (a : Field) (N A : ℝ), Datum a ∧ InBasin β ν N A a ∧
      M < ‖a (1, 0)‖ ∧ adv a a (1, 2) ≠ 0 ∧ a (1, 2) = 0 ∧
      ∃ f, Global β ν a f ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), f t (1, 2) ≠ 0) ∧
        ∀ t, 0 ≤ t → sob 5 (f t) ≤ (512 * N^3 * A)^2 := by
  let m := M + 1
  have hm : 0 < m := by unfold m; positivity
  let N := TwoWaves.scale β ν m
  have hN : 2 ≤ N := TwoWaves.scale_ge_two
  have hN' : 0 < N := by linarith
  let d := m / N^2
  have hd : 0 < d := by unfold d; positivity
  have hd' : |d| ≤ m / N^2 := (abs_of_pos hd).le
  have hi := TwoWaves.in_basin hb hn hm hd'
  have ha := CrossWaves.datum m d (n := 2) le_rfl
  obtain ⟨f, hf, hbound⟩ := global_of_basin hb hu hn ha hi
  refine ⟨twoWaves m d, N, 2*m, ha, hi, ?_, ?_, CrossWaves.mixed m d le_rfl, f, hf, ?_, hbound⟩
  · rw [twoWaves, CrossWaves.fundamental, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    exact lt_add_one M
  · rw [TwoWaves.adv_eq]
    exact_mod_cast (mul_pos hm hd).ne'
  · have h : 0 < (((2 : ℤ) : ℝ) - 1) * m * d := by norm_num; exact mul_pos hm hd
    have hgt := CrossWaves.initial_growth le_rfl (hf 1 one_pos).1 h
    exact hgt.mono fun t ht => norm_pos_iff.mp (by simpa only [zero_mul] using ht)

namespace CrossWaves

variable {β : ℝ} {n : ℤ}

private theorem choose_frequency {M c : ℝ} (hβ : 1/2 < β) (hM : 0 < M) (hc : 0 < c) :
    ∃ n : ℤ, 2 ≤ n ∧ M < (n : ℝ)^β * c ∧ 2*M < (n : ℝ)^(2*β-1) * c^2 := by
  let A := (M / c)^β⁻¹
  let B := (2*M / c^2)^(2*β-1)⁻¹
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max A B))
  obtain ⟨hn', h⟩ := max_lt_iff.mp hn
  obtain ⟨hA,hB⟩ := max_lt_iff.mp h
  refine ⟨n, ?_, ?_, ?_⟩
  · exact_mod_cast hn'.le
  · have hb : 0 < β := by linarith
    have hm := Real.rpow_lt_rpow (by unfold A; positivity) hA hb
    unfold A at hm
    rw [Real.rpow_inv_rpow (by positivity) hb.ne'] at hm
    rw [Int.cast_natCast]
    exact (div_lt_iff₀ hc).mp hm
  · have hb : 0 < 2*β - 1 := by linarith
    have hm := Real.rpow_lt_rpow (by unfold B; positivity) hB hb
    unfold B at hm
    rw [Real.rpow_inv_rpow (by positivity) hb.ne'] at hm
    rw [Int.cast_natCast]
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).mp hm

private theorem transfer_estimate {M c : ℝ} (hn : (2 : ℝ) ≤ n)
    (h : 2*M < (n : ℝ)^(2*β-1) * c^2) :
    M < (n - 1 : ℝ) * ((n : ℝ)^β * c) * (((n : ℝ)^β * c) / (n : ℝ)^2) := by
  have hp : 0 < (n : ℝ) := by linarith
  calc
    M < (n : ℝ)^(2*β-1) * c^2 / 2 := by linarith
    _ = ((n : ℝ) / 2) * (((n : ℝ)^β * c)^2 / (n : ℝ)^2) := by
      rw [Real.rpow_sub_one hp.ne', two_mul, Real.rpow_add hp]
      field_simp
    _ ≤ (n - 1 : ℝ) * (((n : ℝ)^β * c)^2 / (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end CrossWaves

/-- At any fixed exponent strictly above one half, a global solution in the
basin can have arbitrarily large initial transfer to a single empty mode. -/
theorem arbitrarily_large_transfer {β ν M : ℝ} (hβ : 1/2 < β) (hu : β ≤ 1)
    (hν : 0 < ν) (hM : 0 < M) :
    ∃ (a : Field) (n : ℤ) (A : ℝ), 2 ≤ n ∧ Datum a ∧ InBasin β ν n A a ∧
      M < ‖a (1, 0)‖ ∧ a (1, n) = 0 ∧ M < ‖adv a a (1, n)‖ ∧
      ∃ f, Global β ν a f ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), M * t < ‖f t (1, n)‖) ∧
        ∀ t, 0 ≤ t → sob 5 (f t) ≤ (512 * (n : ℝ)^3 * A)^2 := by
  let c := ν / 2^25
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n, hn, hlarge, hh⟩ := CrossWaves.choose_frequency hβ hM hc
  let m := (n : ℝ)^β * c
  let d := m / (n : ℝ)^2
  have hm : 0 < m := hM.trans hlarge
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hs : 2^24 * (2*m) ≤ ν * (n : ℝ)^β := by unfold m c; exact le_of_eq (by ring)
  have hi := CrossWaves.in_basin hn hm le_rfl hs (show |d| ≤ m / (n:ℝ)^2 from (abs_of_pos hd).le)
  have ha := CrossWaves.datum m d hn
  have ht : M < (n-1 : ℝ)*m*d := CrossWaves.transfer_estimate hn' hh
  obtain ⟨f, hf, hbound⟩ := global_of_basin (by linarith) hu hν ha hi
  refine ⟨crossWaves n m d, n, 2*m, hn, ha, hi, ?_, CrossWaves.mixed m d hn, ?_, f, hf,
    CrossWaves.initial_growth hn (hf 1 one_pos).1 ht, hbound⟩
  · rw [CrossWaves.fundamental, Complex.norm_real, Real.norm_eq_abs]
    exact hlarge.trans_le (le_abs_self _)
  · rw [CrossWaves.adv_eq m d hn, Complex.norm_real, Real.norm_eq_abs]
    exact ht.trans_le (le_abs_self _)

end DSQG
