/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumCover
public import Sqg.Power.SumFailure

/-! # Simultaneous cutoff counts at the terminal trace and at regular times -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale)

variable {β ν T : ℝ} {a : Field} {f : History}

/-- The same entry index, threshold and logarithmic cost apply simultaneously
at all regular times in the final half of the interval and on the trace.
The trace estimate imposes no time constraint on the tested scales. -/
theorem cover_window (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ (g : Field) (m : ℕ), RealMeanZero g ∧ Summable (fun k => ‖g k‖^2) ∧ mass g ≤ mass a ∧
      (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (g k))) ∧
      Tendsto (fun t => ham (f t - g)) (𝓝[<] T) (𝓝 0) ∧
      ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → Antitone b →
      ∀ {J : ℕ} (s : Finset ℕ), (∀ j ∈ s, m ≤ j) → (∀ j ∈ s, 5*j ≤ J) →
        (∑ j ∈ s, b (5*j) ≤ coverSum β (amplitude β ν) b J g) ∧
        (∀ t ∈ Ico (T/2) T, (∀ j ∈ s, ν * (scale j)^β * (T-t) ≤ width β) →
          ∑ j ∈ s, b (5*j) ≤ coverSum β (amplitude β ν) b J (f t)) := by
  obtain ⟨g,hr,hg,hm,ht,hd,-⟩ := hf.nonzero_trace hb hu hn
  obtain ⟨i,hi⟩ := lower_cover hb hu (amplitude_pos hb hn) (mass a)
  obtain ⟨p,hp⟩ := eventually_ready hb hn hf.1 a
  refine ⟨g,max i p,hr,hg,hm,ht,hd,?_⟩
  intro b h0 hmon J s hs hJ
  have hs' : ∀ j ∈ s, i ≤ j := fun j hj => (le_max_left _ _).trans (hs j hj)
  have hs'' (j) (hj : j ∈ s) := hp j ((le_max_right _ _).trans (hs j hj))
  refine ⟨hi h0 hmon hg hm s hs' hJ (fun j hj => at_trace hf hb hu hn ht j (hs'' j hj)),?_⟩
  intro t ht' hclock
  have ht0 := (half_pos hf.1).trans_le ht'.1
  have sol := hf.2.1 t ht0 ht'.2
  have hv : t ∈ Icc 0 t := right_mem_Icc.mpr ht0.le
  exact hi h0 hmon (Rayleigh.mass_sum (sol.rapid.atTime hv)).summable (sol.mass_le hb hu hn hv)
    s hs' hJ (fun j hj => pointwise hf hb hu hn j (hs'' j hj) ht' (hclock j hj))

/-- The logarithmic shell count diverges with independent observation
limits. This includes weights tending to zero arbitrarily slowly or with
arbitrarily long plateaus. -/
theorem cover_independent (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) {b : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hd : ¬ Summable b) :
    Tendsto (fun p : ℝ × ℕ => coverSum β (amplitude β ν) b p.2 (f p.1))
      ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨_,m,-,-,-,-,-,h⟩ := cover_window hf hb hu hn
  refine tendsto_atTop.2 fun K => ?_
  have hex : ∃ s : Finset ℕ, (∀ j ∈ s, m ≤ j) ∧ K < ∑ j ∈ s, b (5*j) := by
    by_contra! hw
    apply Floor.Weighted.stride_five h0 hm hd
    apply (summable_nat_add_iff m).mp
    refine summable_of_sum_range_le (c := K) (fun _ => h0 _) (fun n => ?_)
    have ht := hw (Finset.Ico m (m+n)) (fun _ hj => (Finset.mem_Ico.mp hj).1)
    rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at ht
    simpa only [Nat.add_comm m] using ht
  obtain ⟨s,hs,hw⟩ := hex
  have ht : ∀ᶠ t in 𝓝[<] T, ∀ j ∈ s, ν * (scale j)^β * (T-t) ≤ width β := by
    rw [eventually_all_finset]
    intro j _
    have hl : Tendsto (fun t => ν * (scale j)^β * (T-t)) (𝓝[<] T) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := T)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := T) (s := Iio T)))).const_mul
          (ν * (scale j)^β)
    exact hl.eventually (ge_mem_nhds (width_pos hb))
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  have hJ : ∀ᶠ J : ℕ in atTop, ∀ j ∈ s, 5*j ≤ J := by
    rw [eventually_all_finset]
    exact fun j _ => eventually_ge_atTop _
  filter_upwards [((htime.and ht).prod_mk hJ)] with p hp
  exact hw.le.trans ((h h0 hm s hs hp.2).2 p.1 (Ioo_subset_Ico_self hp.1.1) hp.1.2)

end DSQG.Power
