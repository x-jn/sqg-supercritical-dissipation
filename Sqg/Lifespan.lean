/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Maximal time and the continuation alternative

We use an existence interval uniform on bounded sets of the order-five
energy, and uniqueness on closed intervals. The gluing argument checks the
two one-sided equations at every joining time. The supremum is taken only
in the bounded, nonempty case.
-/

@[expose] public section

noncomputable section
namespace DSQG
open Filter Set Topology

variable {β ν S T : ℝ} {a : Field} {f g : History}

private theorem Solves.datumAt (hf : Solves β ν a f S) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Datum (f t) :=
  ⟨hf.reality t ht, hf.rapid.atTime ht⟩

theorem Solves.shorten (hf : Solves β ν a f S) (ht : 0 < T) (hle : T ≤ S) :
    Solves β ν a f T where
  pos := ht
  initial := hf.initial
  reality t h := hf.reality t (Icc_subset_Icc_right hle h)
  rapid m := by
    obtain ⟨b, hb, h⟩ := hf.rapid m
    exact ⟨b, hb, fun t ht => h t (Icc_subset_Icc_right hle ht)⟩
  equation t h k := by
    obtain ⟨z, hz, hd⟩ := hf.equation t (Icc_subset_Icc_right hle h) k
    exact ⟨z, hz, hd.mono (Icc_subset_Icc_right hle)⟩

theorem Solves.of_eqOn (hf : Solves β ν a f S) (hgf : EqOn g f (Icc 0 S)) :
    Solves β ν a g S where
  pos := hf.pos
  initial := (hgf ⟨le_rfl, hf.pos.le⟩).trans hf.initial
  reality t h := by rw [hgf h]; exact hf.reality t h
  rapid m := by
    obtain ⟨b, hb, h⟩ := hf.rapid m
    refine ⟨b, hb, fun t ht => ?_⟩
    rw [hgf ht]
    exact h t ht
  equation t h k := by
    obtain ⟨z, hz, hd⟩ := hf.equation t h k
    refine ⟨z, ?_, ?_⟩
    · rw [hgf h]
      exact hz
    · rw [hgf h]
      exact hd.congr_of_mem (fun _ hs => congrFun (hgf hs) k) h

/-- The second history is measured from its own time zero. -/
def appendHistory (f g : History) (S : ℝ) : History :=
  fun t => if t ≤ S then f t else g (t - S)

theorem appendHistory_left {t : ℝ} (ht : t ≤ S) :
    appendHistory f g S t = f t := ite_eq_left ht

theorem appendHistory_right (hg : Solves β ν (f S) g T) {t : ℝ} (ht : S ≤ t) :
    appendHistory f g S t = g (t - S) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [appendHistory_left le_rfl, sub_self, hg.initial]
  · exact ite_eq_right h.not_ge

private theorem shift_maps (S T : ℝ) :
    MapsTo (fun t => t - S) (Icc S (S + T)) (Icc 0 T) := by
  intro t ht
  exact ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩

theorem UniformRapid.append (hf : UniformRapid f S) (hg : UniformRapid g T)
    (hS : 0 ≤ S) (hT : 0 ≤ T) : UniformRapid (appendHistory f g S) (S + T) := by
  intro m
  obtain ⟨b, hb, hfb⟩ := hf m
  obtain ⟨c, hc, hgc⟩ := hg m
  refine ⟨_, hb.add hc, fun t ht k => ?_⟩
  by_cases h : t ≤ S
  · rw [appendHistory_left h]
    exact le_add_of_le_of_nonneg (hfb t ⟨ht.1, h⟩ k)
      ((mul_nonneg (weight_nonneg m k) (norm_nonneg _)).trans (hgc 0 ⟨le_rfl, hT⟩ k))
  · rw [appendHistory, ite_eq_right h]
    exact le_add_of_nonneg_of_le
      ((mul_nonneg (weight_nonneg m k) (norm_nonneg _)).trans (hfb 0 ⟨le_rfl, hS⟩ k))
      (hgc (t - S) (shift_maps S T ⟨le_of_not_ge h, ht.2⟩) k)

private theorem deriv_on_join {t : ℝ} {u : ℝ → ℂ} {v : ℂ}
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hl : t ∈ Icc 0 S → HasDerivWithinAt u v (Icc 0 S) t)
    (hr : t ∈ Icc S (S+T) → HasDerivWithinAt u v (Icc S (S+T)) t) :
    HasDerivWithinAt u v (Icc 0 (S+T)) t := by
  rw [← Icc_union_Icc_eq_Icc hS (le_add_of_nonneg_right hT)]
  apply HasDerivWithinAt.union
  · by_cases h : t ∈ Icc 0 S
    · exact hl h
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Icc.closure_eq]
  · by_cases h : t ∈ Icc S (S+T)
    · exact hr h
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Icc.closure_eq]

/-- The convolution has a genuine sum at each endpoint. This writes the
one-sided derivative with the same symbol on the two sides of a join. -/
private theorem Solves.derivWithin_frequency (hf : Solves β ν a f S)
    {t : ℝ} (ht : t ∈ Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun s => f s k) (rhs β ν (f t) k) (Icc 0 S) t := by
  obtain ⟨z, hz, hd⟩ := hf.equation _ ht k
  rwa [rhs, adv, hz.tsum_eq]

theorem Solves.append (hf : Solves β ν a f S) (hg : Solves β ν (f S) g T) :
    Solves β ν a (appendHistory f g S) (S + T) where
  pos := add_pos hf.pos hg.pos
  initial := (appendHistory_left hf.pos.le).trans hf.initial
  reality t ht := by
    rcases le_total t S with h | h
    · rw [appendHistory_left h]
      exact hf.reality _ ⟨ht.1, h⟩
    · rw [appendHistory_right hg h]
      exact hg.reality _ (shift_maps S T ⟨h, ht.2⟩)
  rapid := hf.rapid.append hg.rapid hf.pos.le hg.pos.le
  equation t ht k := by
    have hrap := (hf.rapid.append hg.rapid hf.pos.le hg.pos.le).atTime ht
    refine ⟨_, (hrap.summable_interaction hrap k).hasSum, ?_⟩
    change HasDerivWithinAt (fun s => appendHistory f g S s k)
      (rhs β ν (appendHistory f g S t) k) (Icc 0 (S+T)) t
    apply deriv_on_join hf.pos.le hg.pos.le
    · intro h
      rw [appendHistory_left h.2]
      exact (hf.derivWithin_frequency h k).congr_of_mem
        (fun s hs => congrFun (appendHistory_left hs.2) k) h
    · intro h
      rw [appendHistory_right hg h.1]
      have hshift : HasDerivWithinAt (fun r => r - S) 1 (Icc S (S+T)) t :=
        (hasDerivWithinAt_id t (Icc S (S+T))).sub_const S
      have hd := (hg.derivWithin_frequency (shift_maps S T h) k).scomp t hshift (shift_maps S T)
      rw [one_smul] at hd
      exact hd.congr_of_mem (fun s hs => congrFun (appendHistory_right hg hs.1) k) h

private theorem restart_maps {t : ℝ} (ht : 0 ≤ t) (S : ℝ) :
    MapsTo (fun r => r + t) (Icc 0 S) (Icc 0 (t + S)) := by
  intro r hr
  exact ⟨add_nonneg hr.1 ht, (add_le_add_left hr.2 t).trans_eq (add_comm S t)⟩

/-- A change of time origin leaves ν fixed. -/
theorem Solves.restart {t : ℝ} (hf : Solves β ν a f (t + S)) (ht : 0 ≤ t) (hs : 0 < S) :
    Solves β ν (f t) (fun r => f (r + t)) S where
  pos := hs
  initial := by simp
  reality r hr := hf.reality _ (restart_maps ht S hr)
  rapid m := by
    obtain ⟨b, hb, h⟩ := hf.rapid m
    exact ⟨b, hb, fun _ hr => h _ (restart_maps ht S hr)⟩
  equation r hr k := by
    obtain ⟨z, hz, hd⟩ := hf.equation _ (restart_maps ht S hr) k
    refine ⟨z, hz, ?_⟩
    have hshift : HasDerivWithinAt (fun s => s + t) 1 (Icc 0 S) r :=
      (hasDerivWithinAt_id r (Icc 0 S)).add_const t
    simpa only [one_smul, Function.comp_def] using hd.scomp r hshift (restart_maps ht S)

/-- Restarting before a singular time preserves maximality and uniqueness.
Any competing solution can be joined to the original prefix. -/
theorem FiniteMaximal.restart (hf : FiniteMaximal β ν a f T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    FiniteMaximal β ν (f t) (fun r => f (r + t)) (T - t) := by
  refine ⟨sub_pos.mpr ht.2, ?_, ?_⟩
  · intro S hs hst
    exact (hf.2.1 (t + S) (add_pos ht.1 hs) (by linarith)).restart ht.1.le hs
  · intro S g hg
    obtain ⟨hlt, heq⟩ := hf.2.2 _ _ ((hf.2.1 t ht.1 ht.2).append hg)
    refine ⟨by linarith, ?_⟩
    intro r hr
    have h := heq (restart_maps ht.1.le S hr)
    rw [appendHistory_right hg (le_add_of_nonneg_left hr.1), add_sub_cancel_right] at h
    exact h

/-- If a counterexample exists, every shorter positive lifetime occurs at
the same β and ν, with smooth data taken from the original solution. -/
theorem GoalA.short_lifespans (h : GoalA β ν) :
    ∃ T : ℝ, 0 < T ∧ ∀ P ∈ Ioc 0 T, ∃ b, Datum b ∧ ∃ g, FiniteMaximal β ν b g P := by
  obtain ⟨a, ha, T, f, hf⟩ := h
  refine ⟨T, hf.1, fun P hp => ?_⟩
  rcases hp.2.eq_or_lt with heq | hlt
  · exact ⟨a, ha, f, heq.symm ▸ hf⟩
  have ht : T - P ∈ Ioo 0 T := ⟨sub_pos.mpr hlt, sub_lt_self T hp.1⟩
  have hsol := hf.2.1 _ ht.1 ht.2
  refine ⟨f (T - P), hsol.datumAt ⟨ht.1.le, le_rfl⟩, fun r => f (r + (T - P)), ?_⟩
  simpa only [sub_sub_cancel] using hf.restart ht

section Continuation

variable
  (hlocal : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : Field, Datum b →
    sob 5 b ≤ M → ∃ u, Solves β ν b u δ)
  (huniq : ∀ {b u L}, Solves β ν b u L → UniqueThrough β ν b u L)

include hlocal in
/-- A regular right endpoint is strictly below any finite maximal time. -/
theorem Solves.exists_longer (hf : Solves β ν a f S) :
    ∃ U, S < U ∧ ∃ u, Solves β ν a u U := by
  obtain ⟨δ, hδ, hl⟩ := hlocal (sob 5 (f S))
  obtain ⟨g, hg⟩ := hl (f S) (hf.datumAt ⟨hf.pos.le, le_rfl⟩) le_rfl
  exact ⟨S + δ, lt_add_of_pos_right _ hδ, _, hf.append hg⟩

include hlocal in
/-- Uniform local existence at energy at most M excludes that energy
throughout a full left neighbourhood of any finite maximal endpoint. -/
theorem FiniteMaximal.sob_tendsto (hf : FiniteMaximal β ν a f T) :
    Tendsto (fun t => sob 5 (f t)) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨δ, hδ, hl⟩ := hlocal M
  have hnear : max 0 (T - δ) < T := max_lt hf.1 (sub_lt_self T hδ)
  filter_upwards [Ioo_mem_nhdsLT hnear] with t ht
  obtain ⟨hp, hn⟩ := max_lt_iff.mp ht.1
  have hs := hf.2.1 t hp ht.2
  apply le_of_not_gt
  intro h
  obtain ⟨g, hg⟩ := hl (f t) (hs.datumAt ⟨hp.le, le_rfl⟩) h.le
  exact (sub_lt_iff_lt_add.mp hn).not_ge (hf.2.2 _ _ (hs.append hg)).1.le

include huniq in
private theorem canonical_history (a : Field) :
    ∃ u : History, ∀ L v, Solves β ν a v L → EqOn v u (Icc 0 L) := by
  have h : ∀ t : ℝ, ∃ y : Field, ∀ L v, Solves β ν a v L → t ∈ Icc 0 L → v t = y := by
    intro t
    by_cases hex : ∃ S f, Solves β ν a f S ∧ t ∈ Icc 0 S
    · obtain ⟨S, f, hf, ht⟩ := hex
      refine ⟨f t, fun L v hv htv => ?_⟩
      rcases le_total S L with hle | hle
      · exact huniq hf v (hv.shorten hf.pos hle) ht
      · exact (huniq hv f (hf.shorten hv.pos hle) htv).symm
    · exact ⟨a, fun L v hv ht => (hex ⟨L, v, hv, ht⟩).elim⟩
  exact ⟨fun t => (h t).choose, fun L v hv t ht => (h t).choose_spec L v hv ht⟩

include hlocal huniq in
/-- For each datum, either the unique history is global, or the unique
maximal history has positive finite length with divergent order-five energy.
Only the second case uses a real supremum, of a nonempty bounded set. -/
theorem lifespan_alternative {a : Field} (ha : Datum a) :
    (∃ f, Global β ν a f) ∨ ∃ T f, FiniteMaximal β ν a f T ∧
      Tendsto (fun t => sob 5 (f t)) (𝓝[<] T) atTop := by
  let E := {L : ℝ | ∃ u, Solves β ν a u L}
  obtain ⟨δ, hδ, hl⟩ := hlocal (sob 5 a)
  have hmem : δ ∈ E := hl _ ha le_rfl
  obtain ⟨u, hu⟩ := canonical_history huniq a
  have hsolve : ∀ L, 0 < L → (∃ R ∈ E, L < R) → Solves β ν a u L := by
    rintro L hp ⟨R, ⟨v, hv⟩, hlt⟩
    exact (hv.of_eqOn (hu R v hv).symm).shorten hp hlt.le
  by_cases hb : BddAbove E
  · have hmax : FiniteMaximal β ν a u (sSup E) := by
      refine ⟨hδ.trans_le (le_csSup hb hmem), ?_, ?_⟩
      · intro L hp hlt
        exact hsolve L hp (exists_lt_of_lt_csSup ⟨δ, hmem⟩ hlt)
      · intro L v hv
        obtain ⟨R, hlt, hR⟩ := hv.exists_longer hlocal
        exact ⟨lt_csSup_of_lt hb (show R ∈ E from hR) hlt, hu L v hv⟩
    exact Or.inr ⟨sSup E, u, hmax, hmax.sob_tendsto hlocal⟩
  · left
    refine ⟨u, fun L hp => ?_⟩
    have hs := hsolve L hp (not_bddAbove_iff.mp hb L)
    exact ⟨hs, huniq hs⟩

include hlocal huniq in
/-- An endpoint estimate suffices. The bound may depend on the datum and
on the chosen finite horizon, but must hold uniformly up to that horizon. -/
theorem global_of_sob_bound {a : Field} (ha : Datum a)
    (hbound : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ S : ℝ, 0 < S → S < T →
      ∀ f : History, Solves β ν a f S → sob 5 (f S) ≤ M) :
    ∃ f, Global β ν a f := by
  rcases lifespan_alternative hlocal huniq ha with h | ⟨T, f, hm, hd⟩
  · exact h
  obtain ⟨M, hM⟩ := hbound T hm.1
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hm.1
  obtain ⟨t, ht, hgt⟩ := (hnear.and (hd.eventually (eventually_gt_atTop M))).exists
  exact (hgt.not_ge (hM t ht.1 ht.2 f (hm.2.1 t ht.1 ht.2))).elim

include hlocal huniq in
theorem goalA_iff_not_goalB : GoalA β ν ↔ ¬ GoalB β ν := by
  constructor
  · rintro ⟨b, hb, L, v, hm⟩ hall
    obtain ⟨u, hu⟩ := hall b hb
    exact lt_irrefl L (hm.2.2 L u (hu L hm.1).1).1
  · intro hn
    by_contra ha
    apply hn
    intro b hb
    rcases lifespan_alternative hlocal huniq hb with h | ⟨L, v, hm, _⟩
    · exact h
    · exact (ha ⟨b, hb, L, v, hm⟩).elim

end Continuation
end DSQG
