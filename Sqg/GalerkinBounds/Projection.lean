/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Tail
public import Sqg.Fourier.Parseval
public import Sqg.Transport.Maximum
public import Sqg.Synthesis.PhysicalBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Energy flux through a square Fourier projection

The maximum principle, Parseval, and integration by parts in the transport
term give a bound linear in the projection radius. No bound on the physical
velocity in the supremum norm is required.
-/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinBounds
open Set MeasureTheory Filter

variable {a b : Field} {M L : ℝ}

private theorem avg_cont {g : Point → ℝ} (hg : Continuous g) :
    Continuous (fun x => ∫ y in (0 : ℝ)..torusPeriod, g (x,y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => g (x,y)) hg 0 torusPeriod

private theorem avg_le {f g : Point → ℝ} (hg : Continuous g) (h : ∀ x, |f x| ≤ g x) :
    |cellMean f| ≤ cellMean g := by
  rw [cellMean,cellMean,abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le torusPeriod_pos.le
    (Eventually.of_forall (fun x _ => ?_)) ((avg_cont hg).intervalIntegrable _ _)
  have hc : Continuous (fun y => g (x,y)) := hg.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.norm_integral_le_of_norm_le torusPeriod_pos.le
    (Eventually.of_forall (fun y _ => ?_)) (hc.intervalIntegrable _ _)
  rw [Real.norm_eq_abs]
  exact h (x,y)

private theorem avg_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cellMean (fun x => f x + g x) = cellMean f + cellMean g := by
  have hr (x : ℝ) :
      (∫ y in (0 : ℝ)..torusPeriod, f (x,y) + g (x,y)) =
      (∫ y in (0 : ℝ)..torusPeriod, f (x,y)) + (∫ y in (0 : ℝ)..torusPeriod, g (x,y)) :=
    intervalIntegral.integral_add
      ((show Continuous (fun y => f (x,y)) from
        hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((show Continuous (fun y => g (x,y)) from
        hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp only [cellMean, hr, intervalIntegral.integral_add ((avg_cont hf).intervalIntegrable _ _)
    ((avg_cont hg).intervalIntegrable _ _), mul_add]

private theorem avg_mul (c : ℝ) (f : Point → ℝ) :
    cellMean (fun x => c * f x) = c * cellMean f := by
  simp only [cellMean, intervalIntegral.integral_const_mul]
  ring

private theorem adv_rapid (ha : Rapid a) (hb : Rapid b) : Rapid (adv a b) := by
  have h (x : Field) (hx : Rapid x) : UniformRapid (fun _ => x) 1 :=
    fun m => ⟨_,hx m,fun _ _ _ => le_rfl⟩
  exact ((h a ha).adv (h b hb)).atTime (left_mem_Icc.mpr zero_le_one)

private def work (a b : Field) (x : Point) : ℝ :=
  -(scalar (velX a) x * scalar (dx b) x + scalar (velY a) x * scalar (dy b) x) * scalar a x

private theorem work_eq (ha : Datum a) (hb : Datum b) :
    cellMean (work a b) = ∑' k, pair (a k) (adv a b k) := by
  have hr := adv_rapid ha.2 hb.2
  have hp : coeff (work a b) 0 = ∑' p, adv a b p * a (0-p) := by
    rw [← cCoeff_synth_mul hr ha.2,coeff]
    apply congrArg (fun g => cCoeff g 0)
    funext x
    have h : synth (adv a b) x =
        -(synth (velX a) x * synth (dx b) x + synth (velY a) x * synth (dy b) x) :=
      (hasSum_adv ha hb x).tsum_eq
    simp only [work,h,ha.synth_eq,ha.velX.synth_eq,ha.velY.synth_eq,hb.dx.synth_eq,
      hb.dy.synth_eq,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add]
  rw [coeff_zero] at hp
  have hre := congrArg Complex.re hp
  rw [Complex.ofReal_re,Complex.re_tsum (hr.summable_product ha.2 0)] at hre
  rw [hre]
  exact tsum_congr (fun k => by rw [zero_sub,ha.1.2,mul_comm,pair])

private theorem mass_scale (ha : Rapid a) (hb : Rapid b)
    (h : ∀ k, ‖b k‖ ≤ L * ‖a k‖) : mass b ≤ L^2 * mass a := by
  have hs (x : Field) (hx : Rapid x) : Summable (fun k => ‖x k‖^2) := by
    simpa only [weight,pow_zero,one_pow,one_mul] using sob_summable hx 0
  simp only [mass,energy,one_mul,← (hs a ha).tsum_mul_left]
  exact (hs b hb).tsum_le_tsum
    (fun k => by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h k) 2)
    ((hs a ha).mul_left _)

private theorem work_bound (ha : Datum a) (hb : Datum b)
    (hM : 0 ≤ M) (hmax : ∀ x, |scalar a x| ≤ M) (hL : 0 < L)
    (hx : ∀ k, ‖dx b k‖ ≤ L * ‖a k‖) (hy : ∀ k, ‖dy b k‖ ≤ L * ‖a k‖) :
    |cellMean (work a b)| ≤ 2 * M * L * mass a := by
  let U (x : Point) := scalar (velX a) x ^ 2 + scalar (velY a) x ^ 2
  let V (x : Point) := scalar (dx b) x ^ 2 + scalar (dy b) x ^ 2
  have hc {z : Field} (hz : Datum z) : Continuous (fun x => scalar z x ^ 2) :=
    hz.2.differentiable_scalar.continuous.pow 2
  have hU : Continuous U := (hc ha.velX).add (hc ha.velY)
  have hV : Continuous V := (hc hb.dx).add (hc hb.dy)
  have hu : cellMean U ≤ 2 * mass a := by
    rw [show cellMean U = _ from avg_add (hc ha.velX) (hc ha.velY),
      ha.velX.parseval,ha.velY.parseval,two_mul]
    exact add_le_add
      (by simpa using mass_scale ha.2 ha.velX.2 (L := 1) (by simpa using norm_velX_le a))
      (by simpa using mass_scale ha.2 ha.velY.2 (L := 1) (by simpa using norm_velY_le a))
  have hv : cellMean V ≤ 2 * (L^2 * mass a) := by
    rw [show cellMean V = _ from avg_add (hc hb.dx) (hc hb.dy),
      hb.dx.parseval,hb.dy.parseval,two_mul]
    exact add_le_add (mass_scale ha.2 hb.dx.2 hx) (mass_scale ha.2 hb.dy.2 hy)
  have hp (x y : ℝ) : 2 * L * |x * y| ≤ L^2 * x^2 + y^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (L*|x|-|y|),sq_abs x,sq_abs y,
      congrArg (fun v => L^2 * v) (sq_abs x)]
  have ht : |cellMean (fun x => (2*L) * work a b x)| ≤
      cellMean (fun x => M * (L^2 * U x + V x)) := by
    refine avg_le (continuous_const.mul ((continuous_const.mul hU).add hV)) (fun x => ?_)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*L),work,abs_mul,abs_neg,
      ← mul_assoc,mul_comm _ |scalar a x|]
    apply mul_le_mul (hmax x) _ (by positivity) hM
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) ?_
    unfold U V
    linarith only [hp (scalar (velX a) x) (scalar (dx b) x),
      hp (scalar (velY a) x) (scalar (dy b) x)]
  rw [avg_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*L),avg_mul,
    avg_add (f := fun x => L^2*U x) (continuous_const.mul hU) hV,avg_mul] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg L)) hv) hM).trans ?_)
  exact le_of_eq (by ring)

theorem projection_work (ha : Datum a) (hM : 0 ≤ M) (hmax : ∀ x, |scalar a x| ≤ M)
    (R : ℕ) :
    |∑' k, pair (cut R a k) (adv a a k)| ≤ 2 * M * ((R : ℝ)+1) * mass a := by
  have hb : Datum (cut R a) := by
    refine ⟨?_,rapid_cut R a⟩
    rw [← GalerkinODE.field_restrict R ha.1]
    exact GalerkinODE.field_real _
  rw [adv_skew ha.2 ha.2 hb.2 ha.1,abs_neg,← work_eq ha hb]
  apply work_bound ha hb hM hmax (by positivity)
  · intro k
    by_cases hk : inBox R k
    · rw [dx,cut,ite_eq_left hk,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
      have h : |(k.1 : ℝ)| ≤ (R:ℝ) := by exact_mod_cast hk.1
      exact mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    · simp only [dx,cut,ite_eq_right hk,mul_zero,norm_zero]
      positivity
  · intro k
    by_cases hk : inBox R k
    · rw [dy,cut,ite_eq_left hk,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
      have h : |(k.2 : ℝ)| ≤ (R:ℝ) := by exact_mod_cast hk.2
      exact mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    · simp only [dy,cut,ite_eq_right hk,mul_zero,norm_zero]
      positivity

end DSQG.GalerkinBounds
