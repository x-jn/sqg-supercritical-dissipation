/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumShells
public import Sqg.Power.Trace

/-! # Terminal shell conditions for a finite maximal solution -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale)

variable {β ν q T A : ℝ} {a : Field} {f : History}

private theorem kernel_uniform (hb : 0 < β) (a : Field) (m : ℕ) (hA : 0 < A) :
    ∀ᶠ j : ℕ in atTop, ∀ i ∈ Finset.range m, Sum.kernel (β/2) j i * block β i a <
      Sum.threshold β A := by
  rw [eventually_all_finset]
  intro i _
  have hs : Summable (fun j => Sum.kernel (β/2) i j) :=
    summable_of_sum_le (fun j => (Sum.kernel_pos _ _ _).le) (Sum.kernel_sum (half_pos hb) i)
  have h := hs.tendsto_atTop_zero.mul_const (block β i a)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (Sum.threshold_pos hb hA))] with j hj
  rwa [Sum.kernel_comm]

/-- Even with no upper bound on the shell energies, infinitely many
individual shells must carry a definite critical energy. -/
theorem frequent_shell (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (ha : Summable (fun k => ‖a k‖^2))
    (hf : ∀ᶠ j : ℕ in atTop, A * (scale j)^β ≤ U β (scale j) a) :
    ∃ᶠ i : ℕ in atTop, Sum.threshold β A ≤ block β i a := by
  intro he
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  obtain ⟨n,hn⟩ := Sum.start hb hA (mass a)
  obtain ⟨j,hl,hj,hp⟩ := (hf.and ((eventually_ge_atTop n).and (kernel_uniform hb a m hA))).exists
  obtain ⟨i,_,hi⟩ := Sum.witness hb hu hA ha (hn j hj) hl
  rcases lt_or_ge i m with him | him
  · exact hi.not_gt (hp i (Finset.mem_range.mpr him))
  apply hm i him
  refine hi.trans (mul_le_of_le_one_left (Sum.block_pos _ _ _) ?_)
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Endpoint.scale_ge _) (half_pos hb).le)

/-- One and the same weak trace fails every positive finite Besov test
and every decreasing divergent weakening in this family. -/
theorem terminal_besov (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) :
    ∃ g : Field, RealMeanZero g ∧ Summable (fun k => ‖g k‖^2) ∧ mass g ≤ mass a ∧
      (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (g k))) ∧
      Tendsto (fun t => ham (f t - g)) (𝓝[<] T) (𝓝 0) ∧
      (∃ᶠ i : ℕ in atTop, Sum.threshold β (amplitude β ν) ≤ block β i g) ∧
      ∀ q : ℝ, 0 < q → ∀ b : ℕ → ℝ, (∀ j, 0 ≤ b j) → Antitone b → ¬ Summable b →
        ¬ Summable (fun i => b i * (block β i g)^(q/2)) := by
  obtain ⟨g,hr,hs,hm,ht,hd,hl,-⟩ := terminal hf hb hu hn
  have hp := amplitude_pos hb hn
  exact ⟨g,hr,hs,hm,ht,hd,frequent_shell hb hu hp hs hl,
    fun _ hq _ h0 hmon hdiv => obstruction_besov hb hu hq hp h0 hmon hdiv hs hl⟩

theorem besov_independent (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hq : 0 < q) {b : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hd : ¬ Summable b) :
    Tendsto (fun p : ℝ × ℕ => shellSum β q b p.2 (f p.1))
      ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨i,hi⟩ := eventually_ready hb hn hf.1 a
  apply shell_divergence (M := mass a) (f := f) hb hu hq (amplitude_pos hb hn) h0 hm hd
  · filter_upwards [Ioo_mem_nhdsLT hf.1] with t ht
    have hs := hf.2.1 t ht.1 ht.2
    have hv : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
    exact ⟨(Rayleigh.mass_sum (hs.rapid.atTime hv)).summable, hs.mass_le hb hu hn hv⟩
  · exact eventually_atTop.2 ⟨i,fun j hj => eventually_above hf hb hu hn j (hi j hj)⟩

end DSQG.Power
