/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis
public import Sqg.Synthesis.Derivative
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Joint space-time derivatives of Fourier series on a cylinder

Both the history and its coefficientwise time derivative are assumed to
have rapid decay uniform on the time interval. The joint derivative is
obtained by a single termwise differentiation on the closed cylinder.
-/

@[expose] public section
noncomputable section
namespace DSQG.SmoothLift
open Set

variable {g h : History} {S : ℝ} {z : ℝ × Point}

abbrev cylinder (S : ℝ) : Set (ℝ × Point) := Icc 0 S ×ˢ (univ : Set Point)

def lift (g : History) (z : ℝ × Point) : ℂ := synth (g z.1) z.2

def waveFrequency (k : Mode) : (ℝ × Point) →L[ℝ] ℝ :=
  ((k.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (k.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)

def termD (g h : History) (z : ℝ × Point) (k : Mode) : (ℝ × Point) →L[ℝ] ℂ :=
  g z.1 k • (phase k z.2 • (Complex.I • (Complex.ofRealCLM.comp (waveFrequency k)))) +
    phase k z.2 • ((ContinuousLinearMap.toSpanSingleton ℝ (h z.1 k)).comp
      (ContinuousLinearMap.fst ℝ ℝ Point))

private theorem termD_hasDeriv
    (hd : ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun s => g s k) (h t k) (Icc 0 S) t)
    (z : ℝ × Point) (hz : z ∈ cylinder S) (k : Mode) :
    HasFDerivWithinAt (fun p : ℝ × Point => g p.1 k * phase k p.2) (termD g h z k)
      (cylinder S) z := by
  have hm : MapsTo Prod.fst (cylinder S) (Icc 0 S) := fun _ hp => hp.1
  have ht := (hd z.1 hz.1 k).hasFDerivWithinAt.comp z hasFDerivAt_fst.hasFDerivWithinAt hm
  exact ht.mul (((Complex.ofRealCLM.hasFDerivAt.comp z
    (waveFrequency k).hasFDerivAt).const_mul Complex.I).cexp.hasFDerivWithinAt)

private theorem termD_apply (g h : History) (z v : ℝ × Point) (k : Mode) :
    termD g h z k v =
      dx (g z.1) k * phase k z.2 * (v.2.1 : ℂ) +
      dy (g z.1) k * phase k z.2 * (v.2.2 : ℂ) +
      h z.1 k * phase k z.2 * (v.1 : ℂ) := by
  change g z.1 k * (phase k z.2 * (Complex.I *
    (((k.1 : ℝ) * v.2.1 + (k.2 : ℝ) * v.2.2 : ℝ) : ℂ))) +
    phase k z.2 * (v.1 • h z.1 k) = _
  simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    dx, dy]
  ring

private theorem termD_norm (g h : History) (z : ℝ × Point) (k : Mode) :
    ‖termD g h z k‖ ≤ ‖dx (g z.1) k‖ + ‖dy (g z.1) k‖ + ‖h z.1 k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [termD_apply, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · simp only [norm_mul, norm_phase, mul_one, Complex.norm_real]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_fst_le v.2).trans (norm_snd_le v))
      (norm_nonneg _)) (mul_le_mul_of_nonneg_left ((norm_snd_le v.2).trans (norm_snd_le v))
      (norm_nonneg _))
  · simp only [norm_mul, norm_phase, mul_one, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

private theorem termD_summable (hg : Rapid (g z.1)) (hh : Rapid (h z.1)) :
    Summable (termD g h z) :=
  Summable.of_norm_bounded
    ((hg.dx.summable_norm.add hg.dy.summable_norm).add hh.summable_norm) (termD_norm g h z)

def liftD (g h : History) (z : ℝ × Point) : (ℝ × Point) →L[ℝ] ℂ :=
  ∑' k, termD g h z k

theorem liftD_apply (hg : Rapid (g z.1)) (hh : Rapid (h z.1)) (v : ℝ × Point) :
    liftD g h z v =
      lift (fun t => dx (g t)) z * (v.2.1 : ℂ) +
      lift (fun t => dy (g t)) z * (v.2.2 : ℂ) + lift h z * (v.1 : ℂ) := by
  have hv : HasSum (fun k => termD g h z k v) (liftD g h z v) :=
    (termD_summable (z := z) (g := g) (h := h) hg hh).hasSum.mapL
      (ContinuousLinearMap.apply ℝ ℂ v)
  have h₁ := (hg.dx.hasSum_synth z.2).mul_right (v.2.1 : ℂ)
  have h₂ := (hg.dy.hasSum_synth z.2).mul_right (v.2.2 : ℂ)
  have h₃ := (hh.hasSum_synth z.2).mul_right (v.1 : ℂ)
  exact hv.unique (((h₁.add h₂).add h₃).congr_fun (termD_apply g h z v))

theorem hasFDerivWithinAt_lift (hg : UniformRapid g S) (hh : UniformRapid h S)
    (hd : ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun s => g s k) (h t k) (Icc 0 S) t)
    (hz : z ∈ cylinder S) :
    HasFDerivWithinAt (lift g) (liftD g h z) (cylinder S) z := by
  obtain ⟨u, hu, hgu⟩ := hg 1
  obtain ⟨v, hv, hhv⟩ := hh 0
  refine hasFDerivWithinAt_tsum_of_majorant
    (f := fun p : ℝ × Point => fun k => g p.1 k * phase k p.2)
    (g := termD g h) ((convex_Icc _ _).prod (convex_univ : Convex ℝ (univ : Set Point)))
    ((hu.add hu).add hv)
    (fun p hp => ((hg.atTime hp.1).hasSum_synth p.2).summable)
    (termD_hasDeriv hd) ?_ hz
  intro p hp k
  have hm : radius k * ‖g p.1 k‖ ≤ u k := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _)).trans ?_
    simpa only [pow_one] using hgu p.1 hp.1 k
  refine (termD_norm g h p k).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [dx, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_right (abs_fst_le_radius k) (norm_nonneg _)).trans hm
  · rw [dy, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_right (abs_snd_le_radius k) (norm_nonneg _)).trans hm
  · simpa only [pow_zero, one_mul] using hhv p.1 hp.1 k

end DSQG.SmoothLift
