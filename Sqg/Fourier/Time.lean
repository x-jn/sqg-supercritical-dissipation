/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Inversion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Time derivatives of physical Fourier coefficients

The argument works at either endpoint. Uniform continuity of the derivative
on a compact space-time rectangle makes the first-order remainder uniformly
small throughout the period cell. The normalized Fourier functional has norm
at most one and thus preserves this estimate.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Topology Square

namespace Square

def cell : Set Point :=
  Icc (0 : ℝ) torusPeriod ×ˢ Icc (0 : ℝ) torusPeriod

theorem compact_cell : IsCompact cell := isCompact_Icc.prod isCompact_Icc

theorem fc_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    fc (fun x => f x - g x) n = fc f n - fc g n := by
  have hw : Continuous (wave (-n)) := by unfold wave; fun_prop
  have hi : IntervalIntegrable (fun x => wave (-n) x * f x) MeasureTheory.volume
      0 torusPeriod := (hw.mul hf).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => wave (-n) x * g x) MeasureTheory.volume
      0 torusPeriod := (hw.mul hg).intervalIntegrable _ _
  simp only [fc, mul_sub, intervalIntegral.integral_sub hi hj]

end Square

theorem coeff_sub {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) (k : Mode) :
    coeff (fun x => f x - g x) k = coeff f k - coeff g k := by
  have hf' := Complex.continuous_ofReal.comp hf
  have hg' := Complex.continuous_ofReal.comp hg
  have h (x : ℝ) : fc (fun y => (f (x,y) : ℂ) - (g (x,y) : ℂ)) k.2 =
      fc (fun y => (f (x,y) : ℂ)) k.2 - fc (fun y => (g (x,y) : ℂ)) k.2 :=
    fc_sub (hf'.comp (continuous_const.prodMk continuous_id))
      (hg'.comp (continuous_const.prodMk continuous_id)) k.2
  simp only [coeff, cCoeff, Complex.ofReal_sub, h]
  exact fc_sub (continuous_fc hf' _) (continuous_fc hg' _) _

theorem coeff_const_mul (c : ℝ) (f : Point → ℝ) (k : Mode) :
    coeff (fun x => c * f x) k = c • coeff f k := by
  simp only [coeff, cCoeff, Complex.ofReal_mul, fc_const_mul, Complex.real_smul]

theorem norm_coeff_le {f : Point → ℝ} {C : ℝ} (h : ∀ z ∈ cell, ‖f z‖ ≤ C) (k : Mode) :
    ‖coeff f k‖ ≤ C := by
  refine norm_fc_le (fun x hx => norm_fc_le (fun y hy => ?_) _) _
  rw [Complex.norm_real]
  exact h (x,y) ⟨hx,hy⟩

theorem hasDerivWithinAt_coeff {f g : ℝ → Point → ℝ} {S t : ℝ}
    (hf : ∀ s ∈ Icc 0 S, Continuous (f s))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 S ×ˢ univ))
    (hd : ∀ s ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => f r x) (g s x) (Icc 0 S) s)
    (ht : t ∈ Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun s => coeff (f s) k) (coeff (g t) k) (Icc 0 S) t := by
  have hgt : Continuous (g t) := by
    have h : Continuous (fun x : Point => (t,x)) := continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hg.comp h.continuousOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hu : UniformContinuousOn (Function.uncurry g) (Icc 0 S ×ˢ cell) :=
    (isCompact_Icc.prod compact_cell).uniformContinuousOn_of_continuous
      (hg.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let J := Icc 0 S ∩ Metric.ball t δ
  have hcv : Convex ℝ J := (convex_Icc _ _).inter (convex_ball _ _)
  have htJ : t ∈ J := ⟨ht,Metric.mem_ball_self hδ⟩
  have hJ : J ∈ 𝓝[Icc 0 S] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ))
  filter_upwards [hJ] with r hr
  have hrI := hr.1
  rw [← coeff_const_mul, ← coeff_sub (hf r hrI) (hf t ht),
      ← coeff_sub (f := fun x => f r x - f t x) (g := fun x => (r-t) * g t x)
        ((hf r hrI).sub (hf t ht)) (continuous_const.mul hgt)]
  refine norm_coeff_le ?_ k
  intro x hx
  have hb (s : ℝ) (hs : s ∈ J) : ‖g s x - g t x‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hmod (s,x) ⟨hs.1,hx⟩ (t,x) ⟨ht,hx⟩
      (by simpa only [Prod.dist_eq, dist_self, max_lt_iff, and_true, hδ] using
        (Metric.mem_ball.mp hs.2))).le
  let R := fun s => f s x - (s-t) * g t x
  have hdR (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt R (g s x - g t x) J s := by
    have hlin : HasDerivAt (fun r => (r-t) * g t x) (g t x) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).sub_const t).mul_const (g t x)
    exact ((hd s hs.1 x).mono inter_subset_left).sub hlin.hasDerivWithinAt
  have h := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le hdR hb htJ hr
  simpa only [R, sub_self, zero_mul, sub_zero, sub_right_comm (f r x)] using h

end DSQG
