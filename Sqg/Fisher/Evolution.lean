/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Exclusion

/-! # Time-dependent profiles in similarity coordinates -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open MeasureTheory Filter Topology Set

/-- The two variables of F are similarity time s and log radius t. -/
def energy (F : Lift) (s : ℝ) := ∫ t, den (F s) t

def variation (F : Lift) (s : ℝ) := ∫ t, lin (F s) (az F s) t

/-- Ordinary local hypotheses for differentiating a time-dependent integral.
The equality of mixed derivatives is expressed using classical derivatives. -/
structure Temporal (F : Lift) (s : ℝ) : Prop where
  smooth : ∀ᶠ u in 𝓝 s, ∀ t, 0 < F u t ∧
    DifferentiableAt ℝ (fun v => F v t) u ∧
    HasDerivAt (fun v => deriv (F v) t) (deriv (az F u) t) u
  space : Differentiable ℝ (az F s)
  density : ∀ᶠ u in 𝓝 s, Integrable (den (F u))
  measurable : AEStronglyMeasurable (lin (F s) (az F s)) volume
  envelope : ∃ b : RFun, Integrable b ∧ ∀ᶠ u in 𝓝 s,
    ∀ t, ‖lin (F u) (az F u) t‖ ≤ b t

variable {F : Lift} {s β ν : ℝ} {V : Lift} {g : RFun}

theorem Temporal.differentiate (ht : Temporal F s) :
    Integrable (lin (F s) (az F s)) ∧ HasDerivAt (energy F) (variation F s) s := by
  obtain ⟨b, hb, hdom⟩ := ht.envelope
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => den (F u)) (F' := fun u => lin (F u) (az F u))
    (inter_mem ht.smooth hdom) ?_ ht.density.self_of_nhds ht.measurable ?_ hb ?_
  · exact ht.density.mono fun _ hu => hu.aestronglyMeasurable
  · exact ae_of_all _ fun t u hu => hu.2 t
  refine ae_of_all _ fun t u hu => ?_
  rcases hu.1 t with ⟨hp, hf, hd⟩
  convert (hd.fun_pow 2).fun_div hf.hasDerivAt hp.ne' using 1
  · rfl
  simp only [lin, az, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

theorem lin_sum_mul {f h w : RFun} (hd : Differentiable ℝ h)
    (hw : Differentiable ℝ w) (a : ℝ) :
    lin f (fun t => h t + a * w t) = fun t => lin f h t + a * lin f w t := by
  funext t
  have hd' := (hd t).hasDerivAt.fun_add ((hw t).hasDerivAt.const_mul a)
  simp only [lin, hd'.deriv]
  ring


/-- No smallness in the log-radial amplitude is needed. -/
theorem energy_inequality (hs : F s = V 0) (ht : Temporal F s)
    (hc : Classical β V g) (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν)
    (eq : ∀ t, az F s t + residual β ν V g t = 0) :
    variation F s ≤ -(1 + β⁻¹) * energy F s := by
  obtain ⟨hd, hi, hpos⟩ := hc.fractional hb hu
  have hj := ht.differentiate.1
  have hl : law β⁻¹ (V 0) g = fun t => -(az F s t + ν * diffusion β V t) := by
    funext t
    have := eq t
    unfold residual at this
    linarith only [this]
  have hk : lin (V 0) (law β⁻¹ (V 0) g) =
      fun t => (-1:ℝ) * (lin (F s) (az F s) t + ν * lin (V 0) (diffusion β V) t) := by
    rw [hl]
    have hw : Differentiable ℝ (fun t => az F s t + ν * diffusion β V t) :=
      ht.space.add (hd.const_mul ν)
    have hj' := lin_const_mul (V 0) hw (-1)
    rw [lin_sum_mul ht.space hd] at hj'
    simpa only [neg_one_mul, hs] using hj'
  have htot : Integrable (lin (V 0) (law β⁻¹ (V 0) g)) := by
    rw [hk]
    exact (hj.add (hi.const_mul ν)).const_mul (-1)
  have hid := hc.endpoints.law_integral (fun t => hc.heat.pos _ _ le_rfl)
    (hc.estimates.int 0 le_rfl) hc.pairing.1 htot
  rw [hk, integral_const_mul, integral_add hj (hi.const_mul ν), integral_const_mul] at hid
  unfold energy variation
  rw [hs] at hid ⊢
  linarith only [hid, mul_nonneg hn hpos, hc.pairing.2]

end DSQG.Fisher

