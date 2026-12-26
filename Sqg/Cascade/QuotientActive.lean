/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientNest
public import Sqg.Cascade.QuotientSignal
public import Sqg.Cascade.QuotientDefect

/-!
# A mass defect imposes a lower bound on the dissipation

Each cutoff gives an interval with length comparable to the reciprocal
of the clock determined by the actual terminal field.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Set Filter Floor Rayleigh
open Endpoint (scale scale_ge)
open scoped Topology

variable {a b : Field} {f : History} {β ν M T : ℝ}

private theorem uniform_gap (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hs : Summable (fun k => ‖b k‖^2))
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 T, mass b + ε ≤ mass (f t) := by
  by_contra! h
  apply hdef
  refine Quotient.strong_of_mass hf.1 (fun t ht =>
    (hf.2.1 t ht.1 ht.2).rapid.atTime (right_mem_Icc.mpr ht.1.le)) hs htrace ?_
  intro ε hε
  obtain ⟨s,hs',hsmall⟩ := h ε hε
  filter_upwards [Ioo_mem_nhdsLT hs'.2] with t ht
  have hsol := hf.2.1 t (hs'.1.trans ht.1) ht.2
  exact (hsol.mass_antitone hb hu hn (show s ∈ Icc 0 t from ⟨hs'.1.le,ht.1.le⟩)
    (right_mem_Icc.mpr hsol.pos.le) ht.1.le).trans_lt hsmall

/-- The spatial cutoff entering the lower bound is M^(5−β)/B(M), which can
be much larger than the cutoff M controlling the low modes. -/
theorem active_loss (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ j : ℕ, 1 / clock β ν (scale j) a b ≤ T/2 →
      ∀ t ∈ Ico (T - δ / clock β ν (scale j) a b) T,
        c * (high β (scale j) / budget β (scale j) b)^β ≤ massLoss β (f t) := by
  have hβ : 0 < β := by linarith only [hb]
  obtain ⟨b',_,hs,_,ht,_⟩ := hf.nonzero_trace hβ hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  obtain ⟨ε,hε,hgap⟩ := uniform_gap hf hβ hu hn hs htrace hdef
  have hs' := speed_pos hn a
  let δ := min 1 (ε/(8 * speed ν a))
  let σ := ε / 8
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hσ : 0 < σ := by unfold σ; positivity
  have hsmall : 2 * speed ν a * δ ≤ ε/4 := by
    have hδ'' : δ ≤ ε/(8 * speed ν a) := min_le_right _ _
    linarith only [(le_div_iff₀' (by positivity : 0 < 8 * speed ν a)).mp hδ'']
  refine ⟨δ,hδ,hδ',ε/2 * σ^β,by positivity,?_⟩
  intro j hready t ht'
  let M := scale j
  have hm : 1 ≤ M := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hU := budget_pos β hm b
  have hA := clock_pos hb hn hm a b
  have hT : 1 / clock β ν M a b ≤ T/2 := hready
  have htime : T - δ / clock β ν M a b ≤ t := ht'.1
  have hdist : δ / clock β ν M a b ≤ 1 / clock β ν M a b :=
    div_le_div_of_nonneg_right hδ' hA.le
  have ht0 : t ∈ Ioo 0 T :=
    ⟨by linarith only [htime,hdist,hT,hf.1],ht'.2⟩
  have hclose : T-t ≤ δ / clock β ν M a b := by linarith only [htime]
  obtain ⟨hbound,hg⟩ := terminal_interval hf hb hu hn htrace hm ht0 (hclose.trans hdist)
  have hhigh := high_pos β hp
  let R := σ * (high β M / budget β M b)
  have hR : 0 < R := by unfold R; positivity
  have hsmall₁ : 2*(speed ν a * (T-t)) * grad M (f t) ≤ ε/4 := by
    have h := (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht0.2.le)).trans
      ((le_div_iff₀ hA).mp hclose)
    linarith only [mul_le_mul_of_nonneg_left h hs'.le,hsmall]
  have hsmall₂ : R / high β M * Power.U β M (f t) ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_left hbound (div_nonneg hR.le (by positivity))).trans_eq ?_
    unfold R σ
    field_simp
    norm_num
  have hr := (hf.2.1 t ht0.1 ht0.2).rapid.atTime (right_mem_Icc.mpr ht0.1.le)
  have hsplit := split_gap hr hs hβ hu hm hR
    (mul_nonneg hs'.le (sub_nonneg.mpr ht0.2.le)) (mode_control hf hβ hu hn htrace ht0)
  have hl : ε/2 ≤ (R^β)⁻¹ * massLoss β (f t) := by
    linarith only [hgap t ht0,hsmall₁,hsmall₂,hsplit]
  rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hR _)] at hl
  unfold R at hl
  rw [Real.mul_rpow hσ.le (by positivity)] at hl
  change ε/2 * σ^β * (high β M / budget β M b)^β ≤ _
  linarith only [hl]

end DSQG.Cascade.Defect
