/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Pointwise
public import Sqg.Cascade.QuotientTail

/-! # Spectral obstruction at the weak terminal trace -/
@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set Filter Topology Cascade
open Endpoint (scale scale_ge)

variable {β ν t T : ℝ} {a b : Field} {f : History}

/-- The weights on both sides are evaluated at a fixed frequency cutoff
as time tends to the endpoint. -/
theorem eventually_above (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (j : ℕ) (hr : Ready β ν T (scale j) a) :
    ∀ᶠ t in 𝓝[<] T, amplitude ν * normScale β (scale j) ≤ U (scale j) (f t) := by
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  have hl : Tendsto (fun t => ν * (scale j)^β * (T-t)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := T)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := T) (s := Iio T)))).const_mul
        (ν * (scale j)^β)
  filter_upwards [ht,hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 256))] with t htime hs
  exact pointwise hf hb hu hn j hr ⟨htime.1.le,htime.2⟩ hs

theorem at_trace (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (j : ℕ) (hr : Ready β ν T (scale j) a) :
    amplitude ν * normScale β (scale j) ≤ U (scale j) b := by
  obtain ⟨b',-,hb',-,ht,hd,-⟩ := hf.nonzero_trace (by linarith only [hb]) hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  have hZ := Z_trace (scale_ge j) hf.1 (f := f) (fun t hu' =>
    (Rayleigh.mass_sum ((hf.2.1 t hu'.1 hu'.2).rapid.atTime
      (right_mem_Icc.mpr hu'.1.le))).summable) hb' hd
  exact ge_of_tendsto (hZ.const_mul (scale j)) (eventually_above hf hb hu hn j hr)

theorem terminal (hf : FiniteMaximal β ν a f T)
    (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ b : Field, RealMeanZero b ∧ Summable (fun k => ‖b k‖^2) ∧ mass b ≤ mass a ∧
      (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) ∧
      Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0) ∧
      (∀ᶠ j : ℕ in atTop, amplitude ν * normScale β (scale j) ≤ U (scale j) b) ∧
      ¬ Summable (fun k => radius k ^ (4-2*β) * ‖b k‖^2) := by
  obtain ⟨b,hr,hs,hm,ht,hd,-⟩ := hf.nonzero_trace (by linarith only [hb]) hu hn
  obtain ⟨j₀,hj₀⟩ := eventually_ready hb hn hf.1 a
  have hlate : ∀ᶠ j : ℕ in atTop, amplitude ν * normScale β (scale j) ≤ U (scale j) b :=
    eventually_atTop.2 ⟨j₀,fun j hj => at_trace hf hb hu hn ht j (hj₀ j hj)⟩
  refine ⟨b,hr,hs,hm,ht,hd,hlate,?_⟩
  intro h
  have hz := Quotient.Z_vanishes (by linarith only [hb] : 1/2 < β) hu h
  have hg : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨j,hj,hj'⟩ := (hlate.and ((hz.comp hg).eventually
    (gt_mem_nhds (amplitude_pos hn)))).exists
  exact hj'.not_ge ((le_div_iff₀ (norm_pos β (zero_lt_one.trans_le (scale_ge j)))).mpr hj)

end DSQG.Floor
