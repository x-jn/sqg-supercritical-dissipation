/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Pointwise
public import Sqg.Cascade.Split

/-! # The critical Sobolev norm diverges at least logarithmically after squaring -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set Filter Topology Cascade
open Endpoint (scale scale_ge)

variable {β ν t T : ℝ} {a : Field} {f : History}

theorem count (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) (ht : t ∈ Ico (T/2) T)
    (s : Finset ℕ) (hr : ∀ j ∈ s, Ready β ν T (scale j) a)
    (hl : ∀ j ∈ s, ν * (scale j)^β * (T-t) ≤ 256) :
    (s.card : ℝ) * amplitude ν ≤ 32 * critical β (f t) := by
  have ht' := (half_pos hf.1).trans_le ht.1
  have hd := (hf.2.1 t ht' ht.2).datum_at (right_mem_Icc.mpr ht'.le)
  refine le_trans ?_ (critical_sum hb hu hd.2 s)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  exact (le_div_iff₀ (norm_pos β (zero_lt_one.trans_le (scale_ge j)))).mpr
    ((pointwise hf hb hu hn j (hr j hj) ht (hl j hj)).trans (Z_le hd.2 (scale_ge j)))

private theorem precedes (hn : 0 < ν) (hu : β ≤ 1) (ht : t < T)
    {j₀ j : ℕ} (h1 : j₀ ≤ j) (h2 : ¬ (T-t)⁻¹ < ν * scale j₀ * scale (j-j₀)) :
    ν * (scale j)^β * (T-t) ≤ 256 := by
  have h := le_of_not_gt h2
  rw [mul_assoc,← scale_add,Nat.add_sub_of_le h1] at h
  have h' : ν * scale j * (T-t) ≤ 1 :=
    (le_div_iff₀ (sub_pos.mpr ht)).mp (by rwa [one_div])
  have hz : (scale j)^β ≤ scale j :=
    (Real.rpow_le_rpow_of_exponent_le (scale_ge j) hu).trans_eq (Real.rpow_one _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn.le)
    (sub_nonneg.mpr ht.le)).trans (by linarith only [h'])

theorem log_bound (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ C : ℝ, ∀ t ∈ Ico (T/2) T,
      amplitude ν * Real.log (1 / (T-t)) ≤ C + 32 * Real.log 2 * critical β (f t) := by
  obtain ⟨j₀,hr⟩ := eventually_ready hb hn hf.1 a
  let x := ν * scale j₀
  have hx := mul_pos hn (zero_lt_one.trans_le (scale_ge j₀))
  change 0 < x at hx
  refine ⟨amplitude ν * Real.log x,fun t ht => ?_⟩
  have hex : ∃ n : ℕ, (T-t)⁻¹ < x * scale n := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt ((T-t)⁻¹ / x) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,(div_lt_iff₀' hx).mp h⟩
  let n := Nat.find hex
  have hn' : (T-t)⁻¹ < x * scale n := Nat.find_spec hex
  have hv := Real.log_le_log (inv_pos.mpr (sub_pos.mpr ht.2)) hn'.le
  rw [Real.log_mul hx.ne' (zero_lt_one.trans_le (scale_ge n)).ne',
    scale, Real.log_pow] at hv
  have hl := count hf hb hu hn ht (Finset.Ico j₀ (j₀+n))
    (fun j hj => hr j (Finset.mem_Ico.mp hj).1)
    (fun j hj => precedes hn hu ht.2 (Finset.mem_Ico.mp hj).1
      (Nat.find_min hex (show j-j₀ < n by
        have hh := Finset.mem_Ico.mp hj
        omega)))
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hl
  rw [one_div]
  linarith only [mul_le_mul_of_nonneg_left hv (amplitude_pos hn).le,
    mul_le_mul_of_nonneg_right hl (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

end DSQG.Floor
