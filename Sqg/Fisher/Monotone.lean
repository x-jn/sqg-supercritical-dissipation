/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Ancient

/-! # Monotone weighted energy and the exclusion of ancient compressive sheets -/

@[expose] public section
noncomputable section
namespace DSQG.Fisher
open Filter Set Topology

def scaled (c : ℝ) (F : Lift) (s : ℝ) : ℝ := Real.exp ((1+c)*s) * energy F s

variable {V : ℝ → Lift} {g h k d : Lift} {β ν : ℝ} {S : Set ℝ}

/-- No derivative bound on the stream offset in similarity time is needed. -/
theorem scaled_antitone (hS : Convex ℝ S) (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν)
    (ht : ∀ s ∈ S, Temporal (traceAt V) s)
    (hc : ∀ s ∈ S, Classical β (V s) (g s))
    (hh : ∀ s ∈ S, DifferentiableOn ℝ (h s) (Ioi 0))
    (hk : ∀ s ∈ S, DifferentiableOn ℝ (k s) (Ioi 0))
    (htime : ∀ s ∈ S, ∀ y > 0, DifferentiableAt ℝ (fun σ => h σ y) s)
    (he : ∀ s ∈ S, ∀ x y : ℝ, 0 < y → evolving β ν V g h k d s x y = 0) :
    AntitoneOn (scaled β⁻¹ (traceAt V)) S := by
  let a := 1+β⁻¹
  let dE (s : ℝ) := Real.exp (a*s) * a * energy (traceAt V) s +
    Real.exp (a*s) * variation (traceAt V) s
  have hd (s : ℝ) (hs : s ∈ S) : HasDerivAt (scaled β⁻¹ (traceAt V)) (dE s) s := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' s).const_mul a).exp.mul (ht s hs).differentiate.2)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (f' := dE) (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have hs' := interior_subset hs
  have heq := evolution_reduction (ht s hs') (hc s hs') (hh s hs') (hk s hs')
    (htime s hs') (he s hs')
  have hineq : variation (traceAt V) s ≤ -a * energy (traceAt V) s :=
    energy_inequality rfl (ht s hs') (hc s hs') hb hu hn heq
  unfold dE
  linarith only [mul_le_mul_of_nonneg_left hineq (Real.exp_pos (a*s)).le]

/-- An ancient positive amplitude forces exponential growth into the past. -/
theorem ancient_growth (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν)
    (ht : ∀ s < 0, Temporal (traceAt V) s)
    (hc : ∀ s < 0, Classical β (V s) (g s))
    (hh : ∀ s < 0, DifferentiableOn ℝ (h s) (Ioi 0))
    (hk : ∀ s < 0, DifferentiableOn ℝ (k s) (Ioi 0))
    (htime : ∀ s < 0, ∀ y > 0, DifferentiableAt ℝ (fun σ => h σ y) s)
    (he : ∀ s < 0, ∀ x y : ℝ, 0 < y → evolving β ν V g h k d s x y = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ≤ -1, A ≤ scaled β⁻¹ (traceAt V) s := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hp := hc _ hneg
  refine ⟨scaled β⁻¹ (traceAt V) (-1), mul_pos (Real.exp_pos _)
    (hp.endpoints.den_pos (fun t => hp.heat.pos 0 t le_rfl) (hp.estimates.int 0 le_rfl)), ?_⟩
  intro s hs
  exact scaled_antitone (convex_Iio (0:ℝ)) hb hu hn ht hc hh hk htime he
    (show s ∈ Iio (0:ℝ) from hs.trans_lt hneg) hneg hs

theorem no_bounded_ancient (hb : 0 < β) (hu : β < 1) (hn : 0 ≤ ν)
    (ht : ∀ s < 0, Temporal (traceAt V) s)
    (hc : ∀ s < 0, Classical β (V s) (g s))
    (hh : ∀ s < 0, DifferentiableOn ℝ (h s) (Ioi 0))
    (hk : ∀ s < 0, DifferentiableOn ℝ (k s) (Ioi 0))
    (htime : ∀ s < 0, ∀ y > 0, DifferentiableAt ℝ (fun σ => h σ y) s)
    (hbounded : ∃ M : ℝ, ∃ᶠ s in atBot, energy (traceAt V) s ≤ M)
    (d : Lift) :
    ∃ s < 0, ∃ x y : ℝ, 0 < y ∧ evolving β ν V g h k d s x y ≠ 0 := by
  by_contra! he
  obtain ⟨A, ha, hh'⟩ := ancient_growth hb hu hn ht hc hh hk htime he
  obtain ⟨M, hm⟩ := hbounded
  have htend : Tendsto (fun s => (1+β⁻¹)*s) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (by positivity : 0 < 1+β⁻¹)).mpr tendsto_id
  have htM : Tendsto (fun s => Real.exp ((1+β⁻¹)*s) * M) atBot (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp htend).mul_const M
  obtain ⟨s, h1, h2, h3⟩ := (hm.and_eventually
    ((eventually_le_atBot (-1:ℝ)).and (htM.eventually (gt_mem_nhds ha)))).exists
  exact h3.not_ge ((hh' s h2).trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))

end DSQG.Fisher

