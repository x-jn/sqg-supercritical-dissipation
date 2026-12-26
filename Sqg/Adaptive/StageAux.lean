/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Defs
import Mathlib.Tactic.Linarith

/-! # Arithmetic for a single interval between two changes of cutoff -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive.Stage
open Cascade.Wide (span span_pos)

variable {β c f x d P : ℝ}

private theorem refund (hb : 0 < β) (s : ℝ) : 1024 * span β * rho β * s = s := by
  have ht := span_pos hb
  rw [rho, mul_div_cancel₀ _ (show 1024 * span β ≠ 0 by positivity), one_mul]

/-- The incoming budget leaves room both for the barrier increments and
for the two terms paid when moving to the next cutoff. -/
theorem limits (hb : 0 < β) (hc : 0 < c) (hf : 0 ≤ f) (hfx : f ≤ x) (hd : 0 ≤ d)
    (hin : x + (128 * span β * c + d) ≤ cap β / 2)
    (he : P = 2*c + 2*rho β*f) :
    0 < P ∧ P ≤ 1 ∧ x + 32 * span β * P ≤ cap β ∧
      48 * span β * P ≤ 128 * span β * c + f := by
  have hs := span_pos hb
  have hp : 0 < P := by
    have := rho_pos hb
    rw [he]
    positivity
  have hsc := mul_pos hs hc
  have hsp := mul_pos hs hp
  have hpay : 48 * span β * P ≤ 128 * span β * c + f := by
    rw [he]
    linarith only [refund hb f,hf,hsc]
  have hexp : 32 * span β * P ≤ cap β / 2 := by
    linarith only [hsp,hpay,hin,hfx,hd]
  have hcap : cap β ≤ 1 := by
    rw [cap,div_le_iff₀ (mul_pos (by norm_num) (factor_pos β))]
    linarith only [factor_ge hb]
  refine ⟨hp,?_,?_,hpay⟩
  · linarith only [hexp,hcap,le_mul_of_one_le_left hp.le (Ladder.span_ge hb)]
  · linarith only [hexp,hin,hsc,hd]

theorem rate_budget {F : ℝ} (hb : 0 < β) (hp : 0 < P)
    (he : P = 2*c + 2*rho β*f) (hf : F ≤ f + 32 * span β * P) :
    c + rho β * F ≤ P := by
  linarith only [he,hp,refund hb P,mul_le_mul_of_nonneg_left hf (rho_pos hb).le]

end DSQG.Adaptive.Stage
