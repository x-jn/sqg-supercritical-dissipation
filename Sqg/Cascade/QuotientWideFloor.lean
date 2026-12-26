/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideObservation

/-!
# All sufficiently high cutoffs for independently chosen observation powers

The PDE uses β. The observation parameter σ can be taken arbitrarily
small in (0,β]. No exponent depends on the data or on the cutoff.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Set Filter
open Endpoint (scale scale_ge)
open scoped Topology

variable {β ν T : ℝ} {a b : Field} {f : History} {σ : Ioc 0 β}

def degree (β : ℝ) : ℕ := ⌈β⁻¹⌉₊

theorem degree_large (hb : 0 < β) : 1 ≤ (degree β + 1 : ℝ) * β := by
  rw [← div_le_iff₀ hb,one_div]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

def amplitude (σ : Ioc 0 β) (ν : ℝ) :=
  (slack σ.val * ν)^2 / (2 * factor (degree β) σ)

theorem amplitude_pos (σ : Ioc 0 β) (hn : 0 < ν) : 0 < amplitude σ ν :=
  div_pos (pow_pos (mul_pos (slack_pos σ.property.1) hn) _)
    (mul_pos (by norm_num) (factor_pos _ _))

private theorem from_peak (hu : β ≤ 1) (hn : 0 < ν)
    (hs : Summable (fun k => ‖b k‖^2)) {j J : ℕ} (hj : j ≤ J)
    (h : bound σ ν ((scale J)^(β-σ.val/2)) (scale j) ≤
      2 * factor (degree β) σ * U5 (scale j) b) :
    amplitude σ ν * (scale J)^(2*β-σ.val) ≤ Power.U σ.val (scale J) b := by
  have hm := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hN := zero_lt_one.trans_le (scale_ge J)
  have h1 := (bound_lower σ hn hp hN).trans h
  have h2 := U5_compare σ hu hm
    (show scale j ≤ scale J from pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hs
  have hF : 0 < 2 * factor (degree β) σ := mul_pos (by norm_num) (factor_pos _ _)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hF.le)
  rw [mul_left_comm (2 * factor (degree β) σ)] at h3
  have h4 := le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos hp _)
  rw [amplitude,div_mul_eq_mul_div,div_le_iff₀' hF]
  exact h4

/-- Coupled time and cutoff, on the original forward solution. -/
theorem pointwise (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (σ : Ioc 0 β) :
    ∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T, ν * (scale J)^β * (T-t) ≤ 1/8 →
      amplitude σ ν * (scale J)^(2*β-σ.val) ≤ Power.U σ.val (scale J) (f t) := by
  filter_upwards [eventually_ready σ hn hf.1 a] with J hJ
  intro t ht htime
  have hN := zero_lt_one.trans_le (scale_ge J)
  have hK := Real.rpow_pos_of_pos hN (β-σ.val/2)
  obtain ⟨j,hj,hp⟩ := observation_peak hf (degree β) (degree_large hb) hb hu hn hK
    hJ.1 hJ.2 ht J le_rfl htime
  have ht0 := (half_pos hf.1).trans_le ht.1
  have ha := (hf.2.1 t ht0 ht.2).rapid.atTime (right_mem_Icc.mpr ht0.le)
  exact from_peak hu hn (Rayleigh.mass_sum ha).summable hj hp

/-- The same cutoff bound on the genuine Fourier terminal trace, allowing
a possible loss of mass in the weak limit. -/
theorem at_trace (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (σ : Ioc 0 β)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) :
    ∀ᶠ J : ℕ in atTop,
      amplitude σ ν * (scale J)^(2*β-σ.val) ≤ Power.U σ.val (scale J) b := by
  obtain ⟨b',_,hs,_,ht,_,_⟩ := hf.nonzero_trace hb hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  filter_upwards [eventually_ready σ hn hf.1 a] with J hJ
  have hN := zero_lt_one.trans_le (scale_ge J)
  have hK := Real.rpow_pos_of_pos hN (β-σ.val/2)
  obtain ⟨j,hj,hp⟩ := trace_peak hf (degree β) (degree_large hb) hb hu hn hK
    hJ.1 hJ.2 htrace J le_rfl
  refine from_peak hu hn hs hj (hp.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (factor_pos _ _).le
    (by norm_num)) (U5_nonneg (scale_ge j) b)

end DSQG.Cascade.Wide
