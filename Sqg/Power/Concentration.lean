/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Step
public import Sqg.Endpoint.Main

/-! # The critical threshold at one observation time for every power -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set
variable {β ν N T : ℝ} {a : Field} {f : History}

private theorem weight_compare (hb : 0 < β) (hN : 1 ≤ N) (k : Mode) :
    Endpoint.cap N k ^ 2 ≤ (N^6 * N^β) * w β N k := by
  let r := min (radius k) N
  have hr : 0 ≤ r := le_min (radius_nonneg k) (zero_le_one.trans hN)
  change (max 1 r ^ 5 - 1)^2 ≤ (N^6 * N^β) * (r^(4-β))
  rcases le_total r 1 with h | h
  · rw [max_eq_left h]
    norm_num
    positivity
  rw [max_eq_right h]
  have hl : r ≤ N := min_le_right _ _
  have hp := zero_lt_one.trans_le h
  calc
    _ ≤ (r^5)^2 := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ h)) (by linarith) _
    _ = (r^6 * r^β) * r^(4-β) := by
      rw [mul_assoc, ← Real.rpow_add hp, show β + (4-β) = ((4:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hr hl _) (Real.rpow_le_rpow hr hl hb.le)
        (by positivity) (by positivity)) (by positivity)

theorem endpoint_le (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hN : 1 ≤ N) :
    Endpoint.Y N a ≤ (N^6 * N^β) * Y β N a := by
  refine hasSum_le (fun k => ?_) (Endpoint.Y_series ha N).hasSum
    ((Y_series ha hb hu hN).hasSum.mul_left (N^6 * N^β))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_compare hb hN k) (sq_nonneg _)

theorem norm_to_level (β ν N : ℝ) :
    (N^6 * N^β) * level β ν N = Endpoint.level β (size β ν) N := by
  unfold level Endpoint.level
  ring

theorem initial_concentration (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (i : ℕ)
    (ht : width β ≤ ν * (Endpoint.scale i)^β * T)
    (hs : ν * (Endpoint.scale i)^β * T ≤ 2 * width β) :
    level β ν (Endpoint.scale i) / 2 < Y β (Endpoint.scale i) a := by
  by_contra! he
  have hN := Endpoint.scale_ge i
  have hp := zero_lt_one.trans_le hN
  have ht' : remaining β ν (Endpoint.scale i) ∈ Ioo 0 T := by
    refine ⟨remaining_pos hb hn hp,(div_lt_iff₀ (by positivity)).mpr ?_⟩
    linarith only [ht, width_pos hb]
  obtain ⟨s, hs', j, hj, h⟩ := Endpoint.late_tail hf hb hu hn
    (size_pos hb hn) (eps_bound hb hu hn) i ht'
  have hj' : (2:ℝ)^(j - i) * Endpoint.scale i = Endpoint.scale j := by
    rw [Endpoint.scale, Endpoint.scale, ← pow_add,Nat.sub_add_cancel hj.le]
  have hl := iterate hf hb hu hn hN he hs (j-i)
  dsimp only at hl
  rw [hj'] at hl
  have hp' := zero_lt_one.trans_le (Endpoint.scale_ge j)
  have hy := hl s ⟨(sub_le_self _ (remaining_pos hb hn hp').le).trans hs'.1.le,hs'.2⟩
  have hsol := hf.2.1 s (ht'.1.trans hs'.1) hs'.2
  have ha := (hsol.datum_at (right_mem_Icc.mpr hsol.pos.le)).2
  exact h.not_ge ((endpoint_le ha hb hu (Endpoint.scale_ge j)).trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (norm_to_level _ _ _)))

theorem concentration (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : ℕ)
    (hl : width β ≤ ν * (Endpoint.scale i)^β * (T-t))
    (hu' : ν * (Endpoint.scale i)^β * (T-t) ≤ 2 * width β) :
    level β ν (Endpoint.scale i) / 2 < Y β (Endpoint.scale i) (f t) :=
  initial_concentration (hf.restart ht) hb hu hn i hl hu'

end DSQG.Power
