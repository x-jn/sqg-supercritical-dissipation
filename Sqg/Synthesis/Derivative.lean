/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# A summable derivative test on a closed convex domain

The estimate on the normalized remainder works at the time endpoints as
well as in the interior. No derivative outside the time interval is used.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Filter Topology

theorem hasFDerivWithinAt_tsum_of_majorant
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : E → ι → F} {g : E → ι → E →L[ℝ] F} {u : ι → ℝ}
    (hs : Convex ℝ s) (hu : Summable u) (hf : ∀ y ∈ s, Summable (f y))
    (hd : ∀ y ∈ s, ∀ k, HasFDerivWithinAt (fun z => f z k) (g y k) s y)
    (hb : ∀ y ∈ s, ∀ k, ‖g y k‖ ≤ u k) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun z => ∑' k, f z k) (∑' k, g x k) s x := by
  let r := fun y k => ‖y - x‖⁻¹ • (f y k - f x k - (g x k) (y - x))
  have hlim (k : ι) : Tendsto (fun y => r y k) (𝓝[s] x) (𝓝 (0 : F)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [r, norm_smul, norm_inv, norm_norm] using
      hasFDerivWithinAt_iff_tendsto.mp (hd x hx k)
  have hbound : ∀ᶠ y in 𝓝[s] x, ∀ k, ‖r y k‖ ≤ u k + u k := by
    filter_upwards [self_mem_nhdsWithin] with y hy k
    change ‖‖y - x‖⁻¹ • (f y k - f x k - g x k (y - x))‖ ≤ _
    by_cases hyx : y = x
    · have hpos := (norm_nonneg _).trans (hb x hx k)
      simpa [hyx] using add_nonneg hpos hpos
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div, div_le_iff₀ hpos, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => f z k) (f' := fun z => g z k)
        (fun z hz => hd z hz k) (fun z hz => hb z hz k) hx hy
    · exact ((g x k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x hx k) (norm_nonneg _))
  have ht := tendsto_tsum_of_dominated_convergence (f := r) (hu.add hu) hlim hbound
  simp only [tsum_zero] at ht
  have hgs : Summable (g x) := Summable.of_norm_bounded hu (hb x hx)
  rw [hasFDerivWithinAt_iff_tendsto]
  have ht' : Tendsto (fun y => ‖y - x‖⁻¹ •
      ((∑' k, f y k) - (∑' k, f x k) - (∑' k, g x k) (y - x)))
      (𝓝[s] x) (𝓝 (0 : F)) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : HasSum (fun k => g x k (y - x)) ((∑' k, g x k) (y - x)) :=
      hgs.hasSum.mapL (ContinuousLinearMap.apply ℝ F (y - x))
    exact ((((hf y hy).hasSum.sub (hf x hx).hasSum).sub he).const_smul ‖y - x‖⁻¹).tsum_eq
  simpa only [norm_smul, norm_inv, norm_norm, norm_zero] using ht'.norm

end DSQG
