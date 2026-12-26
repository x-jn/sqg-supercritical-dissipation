/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Physical
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination

/-!
# Differentiation up to both time endpoints and the transport symbol

Difference quotients on the closed interval are controlled by a summable
majorant for the derivatives. This also treats the two one-sided time
derivatives without prescribing an extension across either endpoint.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Topology

/-- The sum of a family of differentiable functions on a convex real set can
be differentiated within that set given a summable bound for all derivatives.
No openness or nonempty interior is needed. -/
theorem hasDerivWithinAt_tsum_of_majorant {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Set ℝ} {f g : ℝ → ι → E}
    {u : ι → ℝ} (hs : Convex ℝ s) (hu : Summable u)
    (hf : ∀ y ∈ s, Summable (f y))
    (hd : ∀ y ∈ s, ∀ k, HasDerivWithinAt (fun z => f z k) (g y k) s y)
    (hb : ∀ y ∈ s, ∀ k, ‖g y k‖ ≤ u k) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun z => ∑' k, f z k) (∑' k, g t k) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let q := fun y k => slope (fun z => f z k) t y
  have hq (k : ι) : Tendsto (fun y => q y k) (𝓝[s \ {t}] t) (𝓝 (g t k)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht k)
  have hbound : ∀ᶠ y in 𝓝[s \ {t}] t, ∀ k, ‖q y k‖ ≤ u k := by
    filter_upwards [self_mem_nhdsWithin] with y hy k
    have hyt : y ≠ t := hy.2
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hyt)
    rw [show q y k = (y - t)⁻¹ • (f y k - f t k) from slope_def_module _ _ _,
      norm_smul, norm_inv, inv_mul_eq_div, div_le_iff₀ hpos]
    exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => f z k) (f' := fun z => g z k)
      (fun z hz => hd z hz k) (fun z hz => hb z hz k) ht hy.1
  refine (tendsto_tsum_of_dominated_convergence (f := q) hu hq hbound).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change (∑' k, slope (fun z => f z k) t y) = slope (fun z => ∑' k, f z k) t y
  simp only [slope_def_module]
  exact (((hf y hy.1).hasSum.sub (hf t ht).hasSum).const_smul (y - t)⁻¹).tsum_eq

/-- The two factors of i in velocity times gradient supply a minus sign.
At p = 0 both sides use the zero value of the potential multiplier. -/
theorem transport_symbol (a b : Field) (p q : Mode) :
    (coupling p q : ℂ) * a p * b q =
      -(velX a p * dx b q + velY a p * dy b q) := by
  simp only [coupling, wedge, velX, velY, potential, dx, dy, Pi.neg_apply,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
    div_eq_mul_inv]
  linear_combination
    (-(p.2 : ℂ) * (q.1 : ℂ) + (p.1 : ℂ) * (q.2 : ℂ)) * a p * b q * (radius p : ℂ)⁻¹ *
      Complex.I_sq

end DSQG
