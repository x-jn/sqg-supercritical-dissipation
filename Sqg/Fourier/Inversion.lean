/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Rapid
public import Sqg.Synthesis.Fourier

/-!
# The two inverse Fourier identities on the square torus

Apply the one-variable circle theorem successively, first to the inner
coefficient as a function of the remaining variable, then to the original
slice. Each change of summation order uses absolute summability.
-/

@[expose] public section
noncomputable section

namespace DSQG
open Square

namespace Square

local instance : Fact (0 < torusPeriod) := ⟨torusPeriod_pos⟩

theorem fc_lift (F : AddCircle torusPeriod → ℂ) :
    fc (fun x : ℝ => F x) = AddCircle.fourierCoeff F := by
  funext n
  rw [fc, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, one_div, Complex.real_smul, Complex.ofReal_inv, wave_eq, smul_eq_mul]

theorem tsum_fc {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f torusPeriod)
    (hs : Summable (fc f)) (x : ℝ) :
    ∑' n, fc f n * wave n x = f x := by
  let F : C(AddCircle torusPeriod, ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hf⟩
  have he : fc f = AddCircle.fourierCoeff F := fc_lift F
  rw [he] at hs
  have h := (AddCircle.hasSum_fourier_series_apply_of_summable hs
    (x : AddCircle torusPeriod)).tsum_eq
  simp only [he, wave_eq, smul_eq_mul] at h ⊢
  exact h

theorem fc_tsum {a : ℤ → ℂ} (ha : Summable a) :
    fc (fun x => ∑' n, a n * wave n x) = a := by
  let F : AddCircle torusPeriod → ℂ := fun z => ∑' n, AddCircle.fourier n z • a n
  have he : (fun x => ∑' n, a n * wave n x) = fun x : ℝ => F x := by
    funext x
    simp only [F, wave_eq, smul_eq_mul, mul_comm (AddCircle.fourier _ _)]
  rw [he, fc_lift]
  exact AddCircle.fourierCoeff_tsum_fourier_smul ha.norm

def slice (a : Field) (x : ℝ) (n : ℤ) : ℂ := ∑' m : ℤ, a (m,n) * wave m x

theorem summable_column {a : Field} (ha : Summable (fun k => ‖a k‖)) (n : ℤ) :
    Summable (fun m : ℤ => a (m,n)) := by
  exact (Summable.of_norm ha).comp_injective
    (f := a) (i := fun m => (m,n)) (fun _ _ h => congrArg Prod.fst h)

theorem summable_slice {a : Field} (ha : Summable (fun k => ‖a k‖)) (x : ℝ) : Summable (slice a x) := by
  have h : Summable (fun k : Mode => a k * wave k.1 x) :=
    ha.of_norm_bounded (fun k => by rw [norm_mul, wave_norm, mul_one])
  exact h.prod_symm.prod

theorem synth_slice {a : Field} (ha : Summable (fun k => ‖a k‖)) (x y : ℝ) :
    synth a (x,y) = ∑' n : ℤ, slice a x n * wave n y := by
  have h : Summable (fun k => a k * phase k (x,y)) :=
    ha.of_norm_bounded (fun k => by rw [norm_mul, norm_phase, mul_one])
  rw [synth, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  change (∑' k : Mode, a k.swap * phase k.swap (x,y)) = _
  rw [h.prod_symm.tsum_prod]
  apply tsum_congr
  intro n
  rw [slice, ← tsum_mul_right]
  apply tsum_congr
  intro m
  simp only [phase_eq, Prod.swap_prod_mk, mul_assoc]

theorem continuous_fc {f : Point → ℂ} (hf : Continuous f) (n : ℤ) :
    Continuous (fun x => fc (fun y => f (x,y)) n) := by
  have hc : Continuous (Function.uncurry (fun x y => wave (-n) y * f (x,y))) := by
    change Continuous (fun z : Point => wave (-n) z.2 * f z)
    exact (by unfold wave; fun_prop : Continuous (fun z : Point => wave (-n) z.2)).mul hf
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 torusPeriod)

theorem slice_cCoeff {f : Point → ℂ} (hf : Continuous f) (hp : TorusPeriodic f)
    (ha : Rapid (cCoeff f)) (x : ℝ) :
    slice (cCoeff f) x = fc (fun y => f (x,y)) := by
  funext n
  have h : Function.Periodic (fun s => fc (fun y => f (s,y)) n) torusPeriod := by
    intro s
    have e : (fun y => f (s + torusPeriod,y)) = fun y => f (s,y) :=
      funext fun y => hp.fst y s
    exact congrArg (fun g => fc g n) e
  exact tsum_fc (continuous_fc hf n) h (summable_column ha.summable_norm n) x

end Square

theorem cCoeff_synth_of_summable {a : Field} (ha : Summable (fun k => ‖a k‖)) :
    cCoeff (synth a) = a := by
  funext k
  have he (x : ℝ) : fc (fun y => synth a (x,y)) = slice a x := by
    simp_rw [synth_slice ha]
    exact fc_tsum (summable_slice ha x)
  simp_rw [cCoeff, he]
  exact congrFun (fc_tsum (summable_column ha k.2)) k.1

theorem cCoeff_synth {a : Field} (ha : Rapid a) : cCoeff (synth a) = a :=
  cCoeff_synth_of_summable ha.summable_norm

theorem synth_cCoeff {f : Point → ℂ} (hf : Continuous f) (hp : TorusPeriodic f)
    (ha : Rapid (cCoeff f)) : synth (cCoeff f) = f := by
  funext z
  rcases z with ⟨x,y⟩
  have h := slice_cCoeff hf hp ha x
  have hs := summable_slice ha.summable_norm x
  rw [h] at hs
  rw [synth_slice ha.summable_norm, h]
  exact tsum_fc (hf.comp (continuous_const.prodMk continuous_id)) (hp.snd x) hs y

theorem Datum.coeff_scalar {a : Field} (ha : Datum a) :
    coeff (scalar a) = a := by
  have he : (fun x => (scalar a x : ℂ)) = synth a := funext fun x => (ha.synth_eq x).symm
  rw [coeff, he, cCoeff_synth ha.2]

theorem Datum.cellMean_scalar {a : Field} (ha : Datum a) :
    cellMean (scalar a) = 0 := by
  apply Complex.ofReal_injective
  rw [← coeff_zero, ha.coeff_scalar, ha.1.1, Complex.ofReal_zero]

theorem SmoothDatum.scalar_coeff {f : Point → ℝ} (h : SmoothDatum f) :
    scalar (coeff f) = f := by
  have h' := synth_cCoeff (Complex.continuous_ofReal.comp h.smooth.continuous)
    (fun x k => congrArg Complex.ofReal (h.periodic x k)) h.toDatum.2
  funext x
  exact congrArg Complex.re (congrFun h' x)

end DSQG
