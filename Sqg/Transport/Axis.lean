/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Resolvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Coordinate increments

The same one-dimensional derivative test applies to variations of the
midpoint and to variations of the half length of an increment.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Topology

variable {a : Field} {i : Bool} {x : Point} {h t : ℝ}

/-- The first coordinate corresponds to false. -/
def axisDir : Bool → Point
  | false => (1,0)
  | true => (0,1)

def partialField : Bool → Field → Field
  | false => dx
  | true => dy

def axisShift (i : Bool) (x : Point) (h : ℝ) : Point := x + h • axisDir i

def axisDiff (i : Bool) (a : Field) (x : Point) (h : ℝ) : ℝ :=
  scalar a (axisShift i x h) - scalar a (axisShift i x (-h))

def axisPair (i : Bool) (a : Field) (x : Point) (h : ℝ) : ℝ :=
  scalar a (axisShift i x h) + scalar a (axisShift i x (-h))

theorem Rapid.partialField (ha : Rapid a) (i : Bool) : Rapid (DSQG.partialField i a) := by
  cases i
  · exact ha.dx
  · exact ha.dy

theorem Datum.partialField (ha : Datum a) (i : Bool) : Datum (DSQG.partialField i a) := by
  cases i
  · exact ha.dx
  · exact ha.dy

theorem partial_ellRes (t : ℝ) (i : Bool) (a : Field) :
    partialField i (ellRes t a) = ellRes t (partialField i a) := by
  funext k
  cases i <;> simp only [partialField, dx, dy, ellRes] <;> ring

theorem partial_diss (β : ℝ) (i : Bool) (a : Field) :
    partialField i (diss β a) = diss β (partialField i a) := by
  funext k
  cases i <;> simp only [partialField, dx, dy, diss] <;> ring

theorem partial_commute (i j : Bool) (a : Field) :
    partialField i (partialField j a) = partialField j (partialField i a) := by
  funext k
  cases i <;> cases j <;> simp only [partialField, dx, dy] <;> ring

theorem Rapid.partial_dir (ha : Rapid a) (i : Bool) (x : Point) :
    fderiv ℝ (scalar a) x (axisDir i) = scalar (DSQG.partialField i a) x := by
  rw [ha.fderiv_scalar]
  cases i <;> simp [axisDir, DSQG.partialField]

theorem Rapid.axis_line (ha : Rapid a) (i : Bool) (x : Point) (h : ℝ) :
    HasDerivAt (fun r => scalar a (axisShift i x r))
      (scalar (DSQG.partialField i a) (axisShift i x h)) h := by
  have hline : HasDerivAt (axisShift i x) (axisDir i) h := by
    simpa only [id_eq, one_smul] using!
      ((hasDerivAt_id h).smul_const (axisDir i)).const_add x
  rw [← ha.partial_dir]
  exact (ha.differentiable_scalar _).hasFDerivAt.comp_hasDerivAt h hline

theorem Rapid.axis_length (ha : Rapid a) (i : Bool) (x : Point) (h : ℝ) :
    HasDerivAt (axisDiff i a x) (axisPair i (DSQG.partialField i a) x h) h := by
  have hp := ha.axis_line i x h
  have hn := (ha.axis_line i x (-h)).comp h (hasDerivAt_id h).neg
  simpa only [axisPair, Function.comp_def, id_eq, mul_neg, mul_one, sub_neg_eq_add]
    using! hp.fun_sub hn

theorem Rapid.pair_length (ha : Rapid a) (i : Bool) (x : Point) (h : ℝ) :
    HasDerivAt (axisPair i a x) (axisDiff i (DSQG.partialField i a) x h) h := by
  have hp := ha.axis_line i x h
  have hn := (ha.axis_line i x (-h)).comp h (hasDerivAt_id h).neg
  simpa only [axisDiff, Function.comp_def, id_eq, mul_neg, mul_one, sub_eq_add_neg]
    using! hp.fun_add hn

theorem Rapid.axis_midpoint (ha : Rapid a) (i j : Bool) (x : Point) (h z : ℝ) :
    HasDerivAt (fun r => axisDiff i a (axisShift j x r) h)
      (axisDiff i (DSQG.partialField j a) (axisShift j x z) h) z := by
  have e (r h : ℝ) : axisShift i (axisShift j x r) h = axisShift j (axisShift i x h) r := by
    exact add_right_comm x _ _
  simp only [axisDiff, e]
  exact (ha.axis_line j (axisShift i x h) z).fun_sub (ha.axis_line j (axisShift i x (-h)) z)

/-- Second derivative test stated directly in terms of two derivatives. -/
theorem second_nonpos_at_contact {f g : ℝ → ℝ} {v h : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g v h)
    (hm : IsLocalMax f h) : v ≤ 0 := by
  have hg0 : g h = 0 := hm.hasDerivAt_eq_zero (hd h)
  by_contra! hv
  have he : ∀ᶠ t in 𝓝[>] h, 0 < g t ∧ f t ≤ f h := by
    have hq := (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE h)).eventually
      (lt_mem_nhds hv)
    have hmax : ∀ᶠ t in 𝓝[>] h, f t ≤ f h := hm.filter_mono nhdsWithin_le_nhds
    filter_upwards [hq, self_mem_nhdsWithin, hmax] with t ht ht0 ht1
    rw [slope_def_field, hg0, sub_zero] at ht
    exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr ht0)).mp ht, ht1⟩
  obtain ⟨d, hd₀, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨b, hb, hbd⟩ := exists_between hd₀
  obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hc' : 0 < g c := (hi (show c ∈ Ioo h d from ⟨hc.1, hc.2.trans hbd⟩)).1
  rw [hcv] at hc'
  have hfb : f b ≤ f h := (hi ⟨hb,hbd⟩).2
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hfb) (sub_nonneg.mpr hb.le))) hc'

theorem Rapid.axis_curvature (ha : Rapid a) (j : Bool)
    (hm : ∀ y, axisDiff i a y h ≤ axisDiff i a x h) :
    axisDiff i (DSQG.partialField j (DSQG.partialField j a)) x h ≤ 0 := by
  refine second_nonpos_at_contact (f := fun r => axisDiff i a (axisShift j x r) h)
    (g := fun r => axisDiff i (DSQG.partialField j a) (axisShift j x r) h)
    (h := 0) (ha.axis_midpoint i j x h) ?_ (Eventually.of_forall fun r => ?_)
  · simpa [axisShift] using (ha.partialField j).axis_midpoint i j x h 0
  · simpa [axisShift] using hm (axisShift j x r)

theorem Rapid.axis_resolvent (ha : Rapid a) (ht : 0 < t) (i : Bool) (x : Point) (h : ℝ) :
    t * axisDiff i (DSQG.ellRes t a) x h -
      (axisDiff i (DSQG.partialField i (DSQG.partialField i (DSQG.ellRes t a))) x h +
       axisDiff i (DSQG.partialField (!i) (DSQG.partialField (!i) (DSQG.ellRes t a))) x h) =
       axisDiff i a x h := by
  have hp := ha.resolvent_identity ht (axisShift i x h)
  have hn := ha.resolvent_identity ht (axisShift i x (-h))
  cases i <;> simp only [axisDiff, DSQG.partialField, Bool.not_false, Bool.not_true] <;>
    linarith only [hp,hn]

end DSQG
