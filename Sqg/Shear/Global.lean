/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Bound
public import Sqg.Shear.Parity
public import Sqg.Shear.Transverse
public import Sqg.Barrier

/-! # Global continuation and exponential decay for perturbations of a unit shear -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open Set Filter Topology

variable {β ν h A Y S : ℝ} {a : Field} {f : History}

private def threshold (β h A Y x : ℝ) :=
  (2:ℝ)^23 * (lin β h A Y + alpha β h * Real.sqrt x / Real.sqrt h)

private lemma close_level (hn : 0 < ν) (hc : allowed β ν h A Y a) {u : ℝ}
    (hu : H h a < u) :
    ∃ B ∈ Ioo (H h a) u, threshold β h A Y B < ν := by
  have ht : threshold β h A Y (H h a) < ν := by
    change (2:ℝ)^23 * cost β h A Y a < ν
    linarith only [hn,hc.2.2.2.2.2]
  have hcont : Continuous (threshold β h A Y) := by unfold threshold; fun_prop
  have hupper : ∀ᶠ b in 𝓝[>] (H h a), threshold β h A Y b < ν :=
    (hcont.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  have hint : ∀ᶠ b in 𝓝[>] (H h a), b ∈ Ioo (H h a) u := Ioo_mem_nhdsGT hu
  exact (hint.and hupper).exists

private lemma threshold_mono (β A Y : ℝ) (hh : 0 < h) :
    Monotone (threshold β h A Y) := by
  intro x y hxy
  unfold threshold alpha
  gcongr

private lemma neg_rate (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hh : 0 < h) (ht : h ≤ 1/4) (hA : 0 ≤ A) (hY : 0 ≤ Y) (hm : mass a ≤ A^2)
    (hy : transverse a Y) (hpos : 0 < H h a) (hsmall : threshold β h A Y (H h a) < ν) :
    ν * H h a + 2 * (transfer h a - ν * Z β h a) < 0 := by
  change (2:ℝ)^23 * cost β h A Y a < ν at hsmall
  have hZ := H_le_Z ha.2 hb hu hh ht
  linarith only [transfer_bound ha hb hu hh ht hA hY hm hy,
    mul_le_mul_of_nonneg_left hZ hn.le, mul_lt_mul_of_pos_right hsmall (hpos.trans_le hZ),
    mul_pos hn (hpos.trans_le hZ)]

/-- This comparison uses positive auxiliary levels even when the initial tail vanishes. -/
theorem decay (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hc : allowed β ν h A Y a) (hy : ∀ t ∈ Icc 0 S, transverse (f t) Y) :
    Real.exp (ν*S) * H h (f S) ≤ H h a := by
  by_contra! hbad
  obtain ⟨B,⟨hl,hr⟩,hd⟩ := close_level hn hc hbad
  obtain ⟨hh,ht,hA,hY,hm,_⟩ := hc
  have he : Continuous (fun t => Real.exp (ν*t)) := by fun_prop
  have hw : ContinuousOn (fun t => H h (f t)) (Icc 0 S) :=
    hf.weighted_continuous hb hu (w_bound hh ht)
  apply hr.not_ge
  refine barrier (E := fun t => Real.exp (ν*t) * H h (f t)) (S := S)
    hf.pos (he.continuousOn.mul hw) ?_ ?_
  · simpa only [mul_zero,Real.exp_zero,one_mul,hf.initial] using hl
  intro t hi heq
  change Real.exp (ν*t) * H h (f t) = B at heq
  have htc := Ioo_subset_Icc_self hi
  have hpos : 0 < H h (f t) := by
    apply pos_of_mul_pos_right _ (Real.exp_pos (ν*t)).le
    rw [heq]
    exact (H_nonneg _ _).trans_lt hl
  have hB : H h (f t) ≤ B :=
    (le_mul_of_one_le_left hpos.le (Real.one_le_exp (mul_nonneg hn.le hi.1.le))).trans_eq heq
  have hneg := neg_rate (hf.datum_at htc) hb hu hn hh ht hA hY
    ((hf.mass_le hb hu hn htc).trans hm) (hy t htc) hpos
    ((threshold_mono β A Y hh hB).trans_lt hd)
  have hexp : HasDerivAt (fun s => Real.exp (ν*s)) (Real.exp (ν*t)*ν) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ν).exp
  have hder : HasDerivAt (fun s => H h (f s))
      (2 * (transfer h (f t) - ν * Z β h (f t))) t :=
    hf.weighted_deriv hb hu (w_bound hh ht) hi
  refine ⟨_,hexp.mul hder,?_⟩
  linarith only [mul_neg_of_pos_of_neg (Real.exp_pos (ν*t)) hneg]

theorem continuation (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hc : allowed β ν h A Y a)
    (hy : ∀ {S : ℝ} {f : History}, Solves β ν a f S → ∀ t ∈ Icc 0 S, transverse (f t) Y) :
    ∃ f, Global β ν a f := by
  rcases lifespan_alternative (uniform_local hb hu hn) (fun g => g.unique hb hu hn) ha
    with hgood | ⟨T,f,hmax,_⟩
  · exact hgood
  let B := (3 / h)^6 * (mass a + 4 * H h a)
  have hg := (hmax.sob_three_blowup hn.le).eventually (eventually_gt_atTop B)
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hmax.1
  obtain ⟨s,hs,hbad⟩ := (hnear.and hg).exists
  have hf := hmax.2.1 s hs.1 hs.2
  have hdec : H h (f s) ≤ H h a :=
    (le_mul_of_one_le_left (H_nonneg _ _) (Real.one_le_exp (mul_nonneg hn.le hs.1.le))).trans
      (decay hf hb hu hn hc (hy hf))
  have hi : s ∈ Icc 0 s := ⟨hs.1.le,le_rfl⟩
  have hbnd := sob_control (hf.datum_at hi).2 hc.1 hc.2.1
  exact (hbad.not_ge (hbnd.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hf.mass_le hb hu hn hi) (mul_le_mul_of_nonneg_left hdec (by norm_num)))
    (by positivity)))).elim

theorem parity_stability : ParityStability := by
  intro β ν h A hb hu hn a ha hev hc
  exact continuation ha hb hu hn hc (fun hf _ ht => parity hf hb hu hn hev ht)

theorem full_stability : FullStability := by
  intro β ν h A Y hb hu hn a ha hy hc
  exact continuation ha hb hu hn hc (fun hf _ hi =>
    transverse_drift hf hb hu hn hy hi)

end DSQG.Shear
