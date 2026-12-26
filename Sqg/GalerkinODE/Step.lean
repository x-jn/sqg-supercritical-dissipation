/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform time steps and closed-interval gluing

On a prescribed bounded set of initial values, the smooth finite-dimensional
field admits a common positive time step. The projected paths can be joined
at matching endpoints, since the one-sided derivatives there are prescribed
by the same autonomous equation.
-/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinODE

open Set Metric
open scoped NNReal

theorem uniform_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {F : E → E} (hF : ContDiff ℝ 1 F) (R : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) (x : E), ‖x‖ ≤ R →
      ∃ α : ℝ → E, α t = x ∧ ∀ s ∈ Icc t (t + δ),
        HasDerivWithinAt α (F (α s)) (Icc t (t + δ)) s := by
  let A : ℝ≥0 := R + 1
  have hcompact := isCompact_closedBall (0 : E) (A : ℝ)
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) hcompact
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := C.toNNReal
  let δ := 1 / ((L : ℝ) + 1)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hL
  refine ⟨δ,hδ,?_⟩
  intro t x hx
  let t₀ : Icc t (t + δ) := ⟨t, le_rfl, le_add_of_nonneg_right hδ.le⟩
  have hPL : IsPicardLindelof (fun _ => F) t₀ (0 : E) A R L K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const,
      fun _ _ y hy => (hC y hy).trans (Real.le_coe_toNNReal C), ?_⟩
    change (L : ℝ) * max (t + δ - t) (t - t) ≤ ((R + 1 : ℝ≥0) : ℝ) - R
    rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le, NNReal.coe_add, NNReal.coe_one,
      add_sub_cancel_left]
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ hL]
    linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (by simpa using hx)

structure Segment (β ν : ℝ) (n : ℕ) (s t : ℝ) (f : History) : Prop where
  reality : ∀ r ∈ Icc s t, RealMeanZero (f r)
  support : ∀ r ∈ Icc s t, cut n (f r) = f r
  ode : ∀ r ∈ Icc s t, ∀ k, HasDerivWithinAt (fun v => f v k)
    (cut n (rhs β ν (f r)) k) (Icc s t) r

variable {β ν s t u : ℝ} {n : ℕ} {f g : History}

theorem of_vector {α : ℝ → Space n}
    (hα : ∀ r ∈ Icc s t, HasDerivWithinAt α (vector β ν n (α r)) (Icc s t) r) :
    Segment β ν n s t (fun r => field (α r)) := by
  refine ⟨fun _ _ => field_real _, fun _ _ => field_support _, ?_⟩
  intro r hr k
  rw [← field_vector]
  exact (project n k).hasFDerivAt.comp_hasDerivWithinAt r (hα r hr)

theorem segment_step (β ν : ℝ) (n : ℕ) (R : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (a : Field), RealMeanZero a → ‖restrict n a‖ ≤ R →
      ∃ f, f s = cut n a ∧ Segment β ν n s (s + δ) f := by
  obtain ⟨δ,hδ,h⟩ := uniform_step (vector_smooth β ν n) R
  refine ⟨δ,hδ,?_⟩
  intro s a ha hR
  obtain ⟨α,hα₀,hα⟩ := h s (restrict n a) hR
  refine ⟨fun r => field (α r), ?_, of_vector hα⟩
  simp only [hα₀, field_restrict n ha]

theorem Segment.subset (hf : Segment β ν n s t f) {s' t' : ℝ}
    (hst : Icc s' t' ⊆ Icc s t) : Segment β ν n s' t' f :=
  ⟨fun r hr => hf.reality r (hst hr), fun r hr => hf.support r (hst hr),
    fun r hr k => (hf.ode r (hst hr) k).mono hst⟩

theorem Segment.join (hf : Segment β ν n s t f) (hg : Segment β ν n t u g)
    (hst : s ≤ t) (htu : t ≤ u) (heq : f t = g t) :
    ∃ h : History, h s = f s ∧ Segment β ν n s u h := by
  let h : History := fun r => if r ≤ t then f r else g r
  have left (r : ℝ) (hr : r ≤ t) : h r = f r := ite_eq_left hr
  have right (r : ℝ) (hr : t ≤ r) : h r = g r := by
    rcases hr.eq_or_lt with he | he
    · subst r
      exact (left t le_rfl).trans heq
    · exact ite_eq_right he.not_ge
  have hl : Segment β ν n s t h := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [left r hr.2]
      exact hf.reality r hr
    · intro r hr
      rw [left r hr.2]
      exact hf.support r hr
    · intro r hr k
      rw [left r hr.2]
      exact (hf.ode r hr k).congr_of_mem (fun v hv => congrFun (left v hv.2) k) hr
  have hr : Segment β ν n t u h := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [right r hr.1]
      exact hg.reality r hr
    · intro r hr
      rw [right r hr.1]
      exact hg.support r hr
    · intro r hr k
      rw [right r hr.1]
      exact (hg.ode r hr k).congr_of_mem (fun v hv => congrFun (right v hv.1) k) hr
  refine ⟨h, left s hst, ?_, ?_, ?_⟩
  · intro r hx
    rcases le_total r t with hrt | htr
    · exact hl.reality r ⟨hx.1,hrt⟩
    · exact hr.reality r ⟨htr,hx.2⟩
  · intro r hx
    rcases le_total r t with hrt | htr
    · exact hl.support r ⟨hx.1,hrt⟩
    · exact hr.support r ⟨htr,hx.2⟩
  · intro r hx k
    rcases lt_trichotomy r t with hrt | hrt | htr
    · apply (hl.ode r ⟨hx.1,hrt.le⟩ k).mono_of_mem_nhdsWithin
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio t, Iio_mem_nhds hrt, fun _ hv => ⟨hv.2.1,le_of_lt hv.1⟩⟩
    · subst r
      rw [← Icc_union_Icc_eq_Icc hst htu]
      exact (hl.ode t ⟨hst,le_rfl⟩ k).union (hr.ode t ⟨le_rfl,htu⟩ k)
    · apply (hr.ode r ⟨htr.le,hx.2⟩ k).mono_of_mem_nhdsWithin
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi t, Ioi_mem_nhds htr, fun _ hv => ⟨le_of_lt hv.1,hv.2.2⟩⟩

end DSQG.GalerkinODE
