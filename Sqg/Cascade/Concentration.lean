/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Step
public import Sqg.Endpoint.Main

/-! # A compulsory amount of quadratic energy at the similarity scale -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade
open Set

variable {N β ν T : ℝ} {a : Field} {f : History}

private theorem weight_compare (hN : 1 ≤ N) (k : Mode) :
    Endpoint.cap N k ^ 2 ≤ N^7 * w N k := by
  let r := min (radius k) N
  have hr : 0 ≤ r := le_min (radius_nonneg k) (zero_le_one.trans hN)
  change (max 1 r ^ 5 - 1)^2 ≤ N^7 * r^3
  rcases le_total r 1 with h | h
  · rw [max_eq_left h]
    norm_num
    positivity
  rw [max_eq_right h]
  have h' : r ≤ N := min_le_right _ _
  calc
    _ ≤ (r^5)^2 := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ h)) (by linarith) _
    _ = r^7 * r^3 := by ring
    _ ≤ _ := by gcongr

theorem endpoint_le (ha : Rapid a) (hN : 1 ≤ N) :
    Endpoint.Y N a ≤ N^7 * Y N a := by
  refine hasSum_le (fun k => ?_) (Endpoint.Y_series ha N).hasSum
    ((Y_series ha hN).hasSum.mul_left (N^7))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_compare hN k) (sq_nonneg _)

theorem norm_to_level (β ν : ℝ) (hN : 0 < N) :
    N^7 * capLevel β ν N = Endpoint.level β (ν / 2^32) N := by
  unfold capLevel small Endpoint.level
  rw [show N^7 = N^6 * N by ring, mul_pow, ← norm_identity β hN]
  ring

/-- At this restart, T denotes the remaining maximal smooth lifetime. -/
theorem initial_concentration (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) (i : ℕ)
    (ht : 256 ≤ ν * (Endpoint.scale i)^β * T)
    (hs : ν * (Endpoint.scale i)^β * T ≤ 512) :
    capLevel β ν (Endpoint.scale i) / 2 < Y (Endpoint.scale i) a := by
  by_contra! he
  have hN := Endpoint.scale_ge i
  have hp := zero_lt_one.trans_le hN
  have ht' : remaining β ν (Endpoint.scale i) ∈ Ioo 0 T := by
    refine ⟨remaining_pos β hn hp,(div_lt_iff₀ (by positivity)).mpr ?_⟩
    linarith only [ht]
  have hb0 : 0 < β := by linarith only [hb]
  obtain ⟨s, hs', j, hj, h⟩ := Endpoint.late_tail hf hb0 hu hn
    (by positivity : 0 < ν / 2^32) (eps_bound hb hn) i ht'
  have hj' : (2:ℝ)^(j - i) * Endpoint.scale i = Endpoint.scale j := by
    rw [Endpoint.scale, Endpoint.scale, ← pow_add,Nat.sub_add_cancel hj.le]
  have hl := iterate hf hb hu hn hN he hs (j-i)
  dsimp only at hl
  rw [hj'] at hl
  have hp' := zero_lt_one.trans_le (Endpoint.scale_ge j)
  have hy := hl s ⟨(sub_le_self _ (remaining_pos β hn hp').le).trans hs'.1.le,hs'.2⟩
  have hsol := hf.2.1 s (ht'.1.trans hs'.1) hs'.2
  have ha := (hsol.datum_at (right_mem_Icc.mpr hsol.pos.le)).2
  exact h.not_ge ((endpoint_le ha (Endpoint.scale_ge j)).trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (norm_to_level _ _ hp')))

/-- Necessary concentration at each late time for every matching dyadic scale. -/
theorem concentration (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : ℕ)
    (hl : 256 ≤ ν * (Endpoint.scale i)^β * (T-t))
    (hu' : ν * (Endpoint.scale i)^β * (T-t) ≤ 512) :
    capLevel β ν (Endpoint.scale i) / 2 < Y (Endpoint.scale i) (f t) :=
  initial_concentration (hf.restart ht) hb hu hn i hl hu'

end DSQG.Cascade
