/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientSeries

/-!
# A terminal mass defect forces a summable reciprocal spectrum

For a singular endpoint of a smooth solution, the truncated Hamiltonian
of the terminal Fourier trace obeys a stronger growth condition if
convergence to that trace fails in the mass norm.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Set Filter Floor Rayleigh
open Endpoint (scale scale_ge scale_succ)
open scoped Topology

variable {a b : Field} {f : History} {β ν T M : ℝ}

private theorem cost_eq (hb : 0 < β) (hn : 0 < ν) (hM : 1 ≤ M) (a b : Field) :
    cost β ν M a b * coefficient β ν a =
      (M^(exponent β) / budget β M b) ^ (β+1/2) := by
  have hc := coefficient_pos hb hn a
  have hp' := zero_lt_one.trans_le hM
  have hU := budget_pos β hM b
  have hp : exponent β * (β+1/2) = (5-β)*β-β/2 :=
    div_mul_cancel₀ _ (show β+1/2 ≠ 0 by positivity)
  rw [cost,clock,Real.sqrt_mul (Real.rpow_nonneg hp'.le _),
    Real.div_rpow (high_pos β hp').le hU.le,high_pow β hp',
    Real.div_rpow (Real.rpow_nonneg hp'.le _) hU.le, ← Real.rpow_mul hp'.le,
    hp,Real.rpow_sub hp',Real.rpow_add hU, ← sqrt_pow β hp',← Real.sqrt_eq_rpow]
  have hx : 0 < Real.sqrt (M^β) := by positivity
  have hy : 0 < Real.sqrt (budget β M b) := by positivity
  have hz := Real.rpow_pos_of_pos hU β
  field_simp

theorem budget_series (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    Summable (fun j : ℕ => ((scale j)^(exponent β) / budget β (scale j) b)^(β+1/2)) := by
  have h := (cost_sum hf hb hu hn htrace hdef).mul_right (coefficient β ν a)
  exact h.congr (fun j => cost_eq hb hn (scale_ge j) a b)

theorem dyadic_growth (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun j : ℕ => Power.U β (scale j) b / (scale j)^(exponent β)) atTop atTop := by
  have hs := budget_series hf hb hu hn htrace hdef
  refine tendsto_atTop.mpr ?_
  intro R
  let K := max R 1 + 1
  have hK : 0 < K := add_pos (zero_lt_one.trans_le (le_max_right _ _)) one_pos
  have hq : 0 < β+1/2 := by linarith only [hb]
  filter_upwards [hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (Real.rpow_pos_of_pos (inv_pos.mpr hK) (β+1/2)))] with j hsmall
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge j)) (exponent β)
  have hU := budget_pos β (scale_ge j) b
  have hratio := (Real.rpow_lt_rpow_iff (div_nonneg hp.le hU.le)
    (inv_nonneg.mpr hK.le) hq).mp hsmall
  rw [div_lt_iff₀ hU,lt_inv_mul_iff₀ hK] at hratio
  refine (le_max_left R 1).trans ((le_div_iff₀ hp).mpr ?_)
  unfold K budget at hratio
  linarith only [hratio]

/-- Eventual strict positivity ensures every reciprocal in the tail has
a genuine nonzero denominator. -/
theorem reciprocal_series (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    (∀ᶠ j : ℕ in atTop, 0 < Power.U β (scale j) b) ∧
    Summable (fun j : ℕ => ((scale j)^(exponent β) / Power.U β (scale j) b)^(β+1/2)) := by
  have hs := budget_series hf hb hu hn htrace hdef
  have hg := dyadic_growth hf hb hu hn htrace hdef
  have hq : 0 < β+1/2 := by linarith only [hb]
  have hP (j : ℕ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge j)) (exponent β)
  have hlarge : ∀ᶠ j : ℕ in atTop, (scale j)^(exponent β) ≤ Power.U β (scale j) b := by
    filter_upwards [hg.eventually (eventually_ge_atTop (1:ℝ))] with j hj
    exact (one_le_div (hP j)).mp hj
  refine ⟨hlarge.mono (fun j hj => (hP j).trans_le hj),?_⟩
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hlarge
  apply (summable_nat_add_iff j₀).mp
  refine Summable.of_nonneg_of_le ?_ ?_
    ((summable_nat_add_iff j₀).mpr (hs.mul_left ((2:ℝ)^(β+1/2))))
  · intro i
    exact Real.rpow_nonneg (div_nonneg (hP _).le (Power.U_nonneg β (scale_ge _) b)) _
  intro i
  let j := i+j₀
  have he := hj₀ j (Nat.le_add_left _ _)
  have hU := (hP j).trans_le he
  have hB := budget_pos β (scale_ge j) b
  have hbound : budget β (scale j) b ≤ 2*Power.U β (scale j) b := by
    unfold budget
    linarith only [he]
  have hr : (scale j)^(exponent β) / Power.U β (scale j) b ≤
      2 * ((scale j)^(exponent β) / budget β (scale j) b) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hU hB]
    linarith only [mul_le_mul_of_nonneg_left hbound (hP j).le]
  have h := Real.rpow_le_rpow (div_nonneg (hP j).le hU.le) hr hq.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (div_nonneg (hP j).le hB.le)] at h
  exact h

/-- The forced growth holds at every sufficiently large real cutoff. -/
theorem growth (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun N : ℝ => Power.U β N b / N^(exponent β)) atTop atTop := by
  have hd := dyadic_growth hf hb hu hn htrace hdef
  have hp := (exponent_range hb hu).1
  refine tendsto_atTop.mpr ?_
  intro R
  let K := max R 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (hd.eventually
    (eventually_ge_atTop (K * 2^(exponent β))))
  filter_upwards [eventually_ge_atTop (scale j₀)] with N hN
  have hN1 := (scale_ge j₀).trans hN
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hN1 (by norm_num : (1:ℝ) < 2)
  change scale j ≤ N at hj
  change N < scale (j+1) at hj'
  have hle : j₀ ≤ j := by
    by_contra! h
    have : scale (j+1) ≤ scale j₀ :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    exact hj'.not_ge (this.trans hN)
  have h := hj₀ j hle
  have hjp := zero_lt_one.trans_le (scale_ge j)
  rw [scale_succ] at hj'
  have hn' := zero_lt_one.trans_le hN1
  refine (le_max_left R 1).trans ((le_div_iff₀
    (Real.rpow_pos_of_pos hn' (exponent β))).mpr ?_)
  calc
    K * N^(exponent β) ≤ K * (2 * scale j)^(exponent β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn'.le hj'.le hp) hK.le
    _ = (K * 2^(exponent β)) * (scale j)^(exponent β) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hjp.le,mul_assoc]
    _ ≤ Power.U β (scale j) b := (le_div_iff₀ (Real.rpow_pos_of_pos hjp _)).mp h
    _ ≤ Power.U β N b := trace_mono hf hb hu hn htrace (scale_ge j) hj

end DSQG.Cascade.Defect
