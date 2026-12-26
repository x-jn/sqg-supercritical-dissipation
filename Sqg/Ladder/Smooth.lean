/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forward smoothing over one unit of the observation clock -/
@[expose] public section
noncomputable section
namespace DSQG.Ladder.Frame

open Set Cascade Cascade.Wide

private theorem unit_cutoff (p : Frame) :
    cutoff (degree p.β) p.β p.ν p.K = ((degree p.β + 3 : ℝ) ^ p.β⁻¹) * p.N := by
  have he : (degree p.β + 3 : ℝ) * p.K / p.ν = (degree p.β + 3 : ℝ) * p.N^p.β := by
    rw [K,mul_left_comm,mul_div_cancel_left₀ _ p.hn.ne']
  rw [cutoff,he,Real.mul_rpow (by positivity) (Real.rpow_nonneg p.N_pos.le _),
    Real.rpow_rpow_inv p.N_pos.le p.hb.ne']

/-- A backward observation interval of length one is sampled by restarting
the forward solution at its earlier physical time. The bound at the later
time is independent of the starting fifth moment. -/
theorem unit_smooth (p : Frame) {i : ℕ} {v B : ℝ}
    (hv : 0 ≤ v) (hv' : v+1 ≤ p.top) (hb : 0 < B)
    (h : ∀ z ∈ Icc v (v+1), p.h i z ≤ B ∧ p.rate i z ≤ 1) :
    p.y i v ≤ unitCost p.β * B := by
  have hK := p.K_pos
  have hM := p.M_pos i
  have hD := one_div_pos.mpr hK
  have hs := p.time_mem (show v+1 ∈ Icc 0 p.top from ⟨by linarith only [hv],hv'⟩)
  have ht := p.time_mem (show v ∈ Icc 0 p.top from ⟨hv,by linarith only [hv']⟩)
  have he : p.time (v+1) + 1/p.K = p.time v := by
    unfold time
    rw [add_div]
    ring
  have hsol := p.hf.2.1 (p.time (v+1) + 1/p.K) (add_pos hs.1 hD) (he.trans_lt ht.2)
  have hx := hsol.restart hs.1.le hD
  have hA : p.ν * (p.M i)^p.β ≤ p.K :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le (p.M_le i) p.hb.le) p.hn.le
  have hobs : ∀ r ∈ Icc 0 (1/p.K),
      U5 (p.M i) (p.f (r + p.time (v+1))) ≤ p.M i * (B * p.K^2) ∧
      1024 * grad (p.M i) (p.f (r + p.time (v+1))) ≤ p.K := by
    intro r hr
    have hr₀ := mul_nonneg hr.1 hK.le
    have hr₁ := (le_div_iff₀ hK).mp hr.2
    have hz : v+1-r*p.K ∈ Icc v (v+1) :=
      ⟨by linarith only [hr₁],sub_le_self _ hr₀⟩
    have ht' : r + p.time (v+1) = p.time (v+1-r*p.K) := by
      unfold time
      rw [sub_div,mul_div_cancel_right₀ _ hK.ne']
      ring
    rw [ht']
    obtain ⟨hh,hg⟩ := h _ hz
    refine ⟨mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hK)).mp hh) hM.le, ?_⟩
    exact ((div_le_iff₀ hK).mp hg).trans_eq (one_mul _)
  have hy := Cascade.Wide.smooth hx (degree p.β) (degree_large p.hb) p.hb p.hu p.hn
    (p.M_ge i) hK hA (show 0 < p.M i * (B * p.K^2) by positivity) hobs
  change Y5 (p.M i) (p.f (1/p.K + p.time (v+1))) ≤ _ at hy
  rw [add_comm (1/p.K),he] at hy
  unfold y path
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hK) p.N_pos)).mpr
  refine hy.trans_eq ?_
  rw [mul_left_comm (2 * cutoff _ _ _ _),mul_div_cancel_left₀ _ hM.ne',
    unit_cutoff,unitCost]
  ring

end DSQG.Ladder.Frame
