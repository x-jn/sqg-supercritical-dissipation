/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Bound
public import Sqg.Directed.Clock
public import Sqg.GalerkinBounds.Quantitative
public import Sqg.Fourier.Bridge
public import Sqg.Differentiation

/-! # Pointwise necessary transfer for physical first failure -/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set

variable {a : Field} {f : History} {β ν S T : ℝ}

/-- The full logarithmic derivative is retained until after the time selection. -/
def production (β ν : ℝ) (a : Field) := work a - ν * sobLoss β 3 a

theorem rate_at (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) :
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun x => sob 3 (f x)) (2 * production β ν (f t)) t := by
  intro t ht
  have hs := hf.2.1 ((t+T)/2) (by linarith only [ht.1,ht.2]) (by linarith only [ht.2])
  exact hs.sob_rate_formula hb hu 3 ⟨ht.1, by linarith only [ht.2]⟩

theorem lower_at (hf : FiniteMaximal β ν a f T) (hn : 0 < ν) :
    ∀ t ∈ Ioo 0 T, ((576 * (T-t))⁻¹)^2 < sob 3 (f t) := by
  intro t ht
  have hp := sub_pos.mpr ht.2
  exact (Real.lt_sqrt (by positivity : (0 : ℝ) ≤ (576 * (T-t))⁻¹)).mp
    (hf.sob_three_rate hn.le ⟨ht.1.le, ht.2⟩)

theorem state_at (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : Datum (f t) ∧ mass (f t) ≤ mass a := by
  have hs := hf.2.1 t ht.1 ht.2
  exact ⟨hs.datum_at ⟨ht.1.le, le_rfl⟩, hs.mass_le hb hu hn ⟨ht.1.le, le_rfl⟩⟩

theorem pulse (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (s c B : ℝ) (hs : s < T) (hc : c < 1) :
    ∃ t ∈ Ioo (max 0 s) T, Datum (f t) ∧ mass (f t) ≤ mass a ∧
      (B + c / (T-t)) * sob 3 (f t) < production β ν (f t) := by
  obtain ⟨t,ht,h⟩ := clock_pulse hf.1 (rate_at hf hb hu) (lower_at hf hn) s c B hs hc
  obtain ⟨hd,hm⟩ := state_at hf hb hu hn ⟨(max_lt_iff.mp ht.1).1,ht.2⟩
  exact ⟨t,ht,hd,hm,h⟩

theorem directional (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    DirectedLoss β ν T f := by
  intro N s c hs hc
  obtain ⟨t,ht,hd,hm,h⟩ := pulse hf hb hu hn s (max c 0) (lowBudget N (mass a)) hs
    (max_lt hc zero_lt_one)
  refine ⟨t, ht, ?_⟩
  by_contra! hbad
  have hp := sub_pos.mpr ht.2
  exact (not_le.mpr h) (work_after_loss hd hb hu hn.le hm
    (div_nonneg (le_max_right c 0) hp.le) (N := N) fun q hq =>
      (hbad q hq).trans (add_le_add_right
        (div_le_div_of_nonneg_right (le_max_left c 0) hp.le) _))

theorem physical_directional {φ : Point → ℝ} {θ : PhysicalPath}
    (hf : ClassicalFiniteMaximal β ν φ θ T) (ha : SmoothDatum φ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    DirectedLoss β ν T (fun t => coeff (θ t)) :=
  directional (hf.toSpectral ha hb hu) hb hu hn

end DSQG.Directed
