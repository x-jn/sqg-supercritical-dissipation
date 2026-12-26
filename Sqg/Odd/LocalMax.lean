/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LeftRightNhds

/-! # The ordinary Laplacian at a local maximum of a periodic scalar -/

@[expose] public section
noncomputable section
namespace DSQG.North

open Set Filter Topology

private theorem second_nonpos_local {f g : ℝ → ℝ} {v : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g v 0)
    (hm : IsLocalMax f 0) : v ≤ 0 := by
  have hg0 : g 0 = 0 := hm.hasDerivAt_eq_zero (hd 0)
  have hm' : {t : ℝ | f t ≤ f 0} ∈ 𝓝[≥] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds hm
  obtain ⟨b, hb, hi⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hm'
  by_contra! hv
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    have hq := (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (lt_mem_nhds hv)
    filter_upwards [hq, self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).mp ht
  obtain ⟨d, hd₀, hj⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hp : 0 < min b d := lt_min hb hd₀
  obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope f g hp
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hc' : 0 < g c := hj ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩
  have hs : f (min b d) ≤ f 0 := hi ⟨hp.le, min_le_left _ _⟩
  rw [hcv] at hc'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (sub_nonneg.mpr hp.le))) hc'

private theorem line_deriv {a : Field} (ha : Rapid a) (x v : Point) (z : ℝ) :
    HasDerivAt (fun r : ℝ => scalar a (x + r • v))
      (scalar (DSQG.dx a) (x + z • v) * v.1 + scalar (DSQG.dy a) (x + z • v) * v.2) z := by
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v z := by
    simpa using ((hasDerivAt_id z).smul_const v).const_add x
  rw [← ha.fderiv_scalar]
  exact (ha.differentiable_scalar _).hasFDerivAt.comp_hasDerivAt z hl

/-- At a local maximum in the lifted plane both axial second derivatives are nonpositive. -/
theorem laplacian_local {a : Field} (ha : Rapid a) {x : Point} (hm : IsLocalMax (scalar a) x) :
    scalar (DSQG.dx (DSQG.dx a)) x + scalar (DSQG.dy (DSQG.dy a)) x ≤ 0 := by
  have hline (v : Point) : IsLocalMax (fun r : ℝ => scalar a (x + r • v)) 0 := by
    have hc : ContinuousAt (fun r : ℝ => x + r • v) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).continuousAt
    exact IsLocalMax.comp_continuous (f := scalar a) (g := fun r : ℝ => x + r • v)
      (by simpa using hm) hc
  refine add_nonpos ?_ ?_
  · let v : Point := (1,0)
    refine second_nonpos_local (g := fun r : ℝ => scalar (DSQG.dx a) (x + r • v))
      ?_ ?_ (hline v)
    · intro t
      simpa only [v, mul_one, mul_zero, add_zero] using line_deriv ha x v t
    · simpa [v] using line_deriv ha.dx x v 0
  · let v : Point := (0,1)
    refine second_nonpos_local (g := fun r : ℝ => scalar (DSQG.dy a) (x + r • v))
      ?_ ?_ (hline v)
    · intro t
      simpa only [v, mul_one, mul_zero, zero_add] using line_deriv ha x v t
    · simpa [v] using line_deriv ha.dy x v 0

end DSQG.North
