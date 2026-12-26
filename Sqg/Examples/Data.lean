/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Basin
public import Sqg.Physical
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

/-! # Initial transfer between two Fourier shells on the square torus -/
@[expose] public section
noncomputable section
namespace DSQG
open Filter Topology

/-- Fourier coefficients of 2m cos(x₁) + 2d cos(nx₂) for n ≥ 2. -/
def crossWaves (n : ℤ) (m d : ℝ) : Field := fun k =>
  if |k.1| = 1 ∧ k.2 = 0 then m
  else if k.1 = 0 ∧ |k.2| = n then d else 0

namespace CrossWaves

variable {n : ℤ} (m d : ℝ)

private def modes (n : ℤ) : Finset Mode := {(1, 0), (-1, 0), (0, n), (0, -n)}

private theorem vanishes {k : Mode} (hk : k ∉ modes n) : crossWaves n m d k = 0 := by
  rcases k with ⟨i,j⟩
  simp only [modes, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
  change (if |i| = 1 ∧ j = 0 then (m : ℂ)
    else if i = 0 ∧ |j| = n then (d : ℂ) else 0) = 0
  have hx : ¬(|i| = 1 ∧ j = 0) := by
    rintro ⟨hi, hj⟩
    rcases eq_or_eq_neg_of_abs_eq hi with h | h
    · exact hk (.inl ⟨h, hj⟩)
    · exact hk (.inr (.inl ⟨h, hj⟩))
  have hy : ¬(i = 0 ∧ |j| = n) := by
    rintro ⟨hi, hj⟩
    rcases eq_or_eq_neg_of_abs_eq hj with h | h
    · exact hk (.inr (.inr (.inl ⟨hi, h⟩)))
    · exact hk (.inr (.inr (.inr ⟨hi, h⟩)))
  simp only [hx, hy, ↓reduceIte]

theorem datum (hn : 2 ≤ n) : Datum (crossWaves n m d) := by
  have h0 : 0 ≠ n := by omega
  refine ⟨⟨by simp [crossWaves, h0], fun k => ?_⟩, fun _ => ?_⟩
  · simp [crossWaves]
  · refine summable_of_ne_finset_zero (s := modes n) (fun k hk => ?_)
    simp [vanishes m d hk]

@[simp] theorem fundamental : crossWaves n m d (1, 0) = (m : ℂ) := by
  norm_num [crossWaves]

theorem second (hn : 2 ≤ n) : crossWaves n m d (0, n) = (d : ℂ) := by
  norm_num [crossWaves, abs_of_nonneg (by omega : 0 ≤ n)]

theorem mixed (hn : 2 ≤ n) : crossWaves n m d (1, n) = 0 := by
  norm_num [crossWaves, show n ≠ 0 by omega]

private theorem phase_real (k : Mode) (x : Point) :
    (phase k x).re = Real.cos ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) := by
  simp [phase, Complex.exp_re]

theorem scalar_eq (hn : 2 ≤ n) (x : Point) :
    scalar (crossWaves n m d) x = 2*m*Real.cos x.1 + 2*d*Real.cos ((n : ℝ)*x.2) := by
  unfold scalar synth
  rw [tsum_eq_sum (s := modes n) (fun k hk => by simp [vanishes m d hk])]
  norm_num [modes, crossWaves, Complex.add_re, Complex.mul_re, phase_real, neg_mul,
    show n ≠ -n by omega, abs_of_nonneg (by omega : 0 ≤ n), Real.cos_neg]
  ring

private theorem moment (hn : 2 ≤ n) (w : Mode → ℝ) :
    energy w (crossWaves n m d) =
      (w (1, 0) + w (-1, 0)) * m^2 + (w (0, n) + w (0, -n)) * d^2 := by
  unfold energy
  rw [tsum_eq_sum (s := modes n) (fun k hk => by simp [vanishes m d hk])]
  norm_num [modes, crossWaves, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show n ≠ -n by omega, abs_of_nonneg (by omega : 0 ≤ n)]
  ring

private theorem radius_pos_axis (hn : 2 ≤ n) : radius (0, n) = n := by
  have h : 0 ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
  simp [radius, Real.sqrt_sq h]

private theorem radius_neg_axis (hn : 2 ≤ n) : radius (0, -n) = n := by
  simpa using (radius_neg (0, n)).trans (radius_pos_axis hn)

theorem mass_eq (hn : 2 ≤ n) : mass (crossWaves n m d) = 2 * m^2 + 2 * d^2 := by
  rw [mass, moment m d hn]
  ring

theorem excess_eq (hn : 2 ≤ n) :
    excess (crossWaves n m d) = 2 * (1 - (n : ℝ)⁻¹) * d^2 := by
  rw [excess, mass_eq m d hn, ham, moment m d hn, radius_pos_axis hn, radius_neg_axis hn]
  norm_num [radius]
  ring

theorem sob_eq (hn : 2 ≤ n) :
    sob 5 (crossWaves n m d) = 2 * 2^10 * m^2 + 2 * (1+(n:ℝ))^10 * d^2 := by
  rw [sob, moment m d hn]
  simp only [weight, radius_pos_axis hn, radius_neg_axis hn,
    show radius (1, 0) = 1 by norm_num [radius],
    show radius (-1, 0) = 1 by norm_num [radius]]
  ring

/-- At (1,n) the two orderings contribute nmd and −md.
The nonlinear transfer survives symmetrization. -/
theorem adv_eq (hn : 2 ≤ n) :
    adv (crossWaves n m d) (crossWaves n m d) (1, n) = (((n-1 : ℝ)*m*d : ℝ) : ℂ) := by
  unfold adv
  rw [tsum_eq_sum (s := modes n) (fun k hk => by simp [interaction, vanishes m d hk])]
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  norm_num [modes, interaction, coupling, wedge, crossWaves,
    show n ≠ -n by omega, show n+n ≠ 0 by omega, show n ≠ 0 by omega,
    abs_of_nonneg (by omega : 0 ≤ n), radius, Real.sqrt_sq hp.le, sub_neg_eq_add]
  field_simp
  ring

theorem mixed_deriv (hn : 2 ≤ n) {β ν S : ℝ} {f : History}
    (hf : Solves β ν (crossWaves n m d) f S) :
    HasDerivWithinAt (fun t => f t (1, n)) (((n-1 : ℝ)*m*d : ℝ) : ℂ) (Set.Icc 0 S) 0 := by
  obtain ⟨z, hz, hd⟩ := hf.equation 0 ⟨le_rfl, hf.pos.le⟩ (1, n)
  have ht : z = (((n-1 : ℝ)*m*d : ℝ) : ℂ) := by
    rw [← hz.tsum_eq, hf.initial]
    exact adv_eq m d hn
  simpa only [ht, hf.initial, mixed m d hn, mul_zero, sub_zero] using hd

variable {β ν N : ℝ} {m d : ℝ}

theorem in_basin (hn : 2 ≤ n) (hm : 0 < m) (hN : (n : ℝ) ≤ N)
    (hs : 2^24 * (2*m) ≤ ν * N^β) (hd : |d| ≤ m / N^2) :
    InBasin β ν N (2*m) (crossWaves n m d) := by
  have hk : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hK
  have hd' : d^2 ≤ m^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd.trans (div_le_self hm.le (one_le_pow₀ hK))) 2
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg d) (sq_nonneg N))
    ((le_div_iff₀ (sq_pos_of_pos hp)).mp hd) 2
  rw [mul_pow, sq_abs, ← pow_mul, show (2:ℕ)*2 = 4 from rfl] at h
  refine ⟨hK, by positivity, hs, ?_, ?_, ?_⟩
  · rw [mass_eq m d hn]
    linarith only [hd']
  · rw [excess_eq m d hn]
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith only [h, mul_nonneg hinv (mul_nonneg (sq_nonneg d) (pow_nonneg hp.le 4)),
      sq_nonneg m]
  · rw [sob_eq m d hn]
    have hpow := le_mul_of_one_le_left (sq_nonneg m) (one_le_pow₀ (n := 6) hK)
    have hfac : (1+(n:ℝ))^10 ≤ (2*N)^10 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith only [hpow, sq_pos_of_pos hm, mul_le_mul_of_nonneg_right hfac (sq_nonneg d),
      mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 6)]

theorem initial_growth (hn : 2 ≤ n) {S M : ℝ} {f : History}
    (hf : Solves β ν (crossWaves n m d) f S) (hM : M < (n - 1 : ℝ) * m * d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M * t < ‖f t (1, n)‖ := by
  have h := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Set.Ioc 0 S by simp)).mp
      ((mixed_deriv m d hn hf).mono Set.Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT hf.pos] at h
  have hM' : M < ‖(((n - 1 : ℝ) * m * d : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hM.trans_le (le_abs_self _)
  filter_upwards [h.norm.eventually_const_lt hM', self_mem_nhdsWithin] with t ht ht0
  have ht' : 0 < t := ht0
  simp only [slope_def_module, hf.initial, mixed m d hn, sub_zero, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos ht', inv_mul_eq_div] at ht
  exact (lt_div_iff₀ ht').mp ht

end CrossWaves
end DSQG
