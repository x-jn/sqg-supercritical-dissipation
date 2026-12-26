/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Parseval
public import Sqg.Synthesis

/-!
# Physical and Fourier data for periodic SQG

`fourierEquiv` identifies exactly the real smooth mean-zero periodic lifts
and the conjugate-symmetric rapidly decreasing arrays with vanishing zero
mode. The inverse is the real part of a series proved to have zero imaginary
part. No size assumption is imposed in either direction.
-/

@[expose] public section
noncomputable section
namespace DSQG

theorem Datum.toSmoothDatum {a : Field} (ha : Datum a) : SmoothDatum (scalar a) :=
  ⟨ha.2.smooth, ha.2.periodic, ha.cellMean_scalar⟩

def fourierEquiv : { f : Point → ℝ // SmoothDatum f } ≃ { a : Field // Datum a } where
  toFun f := ⟨coeff f.val, f.property.toDatum⟩
  invFun a := ⟨scalar a.val, a.property.toSmoothDatum⟩
  left_inv f := Subtype.ext f.property.scalar_coeff
  right_inv a := Subtype.ext a.property.coeff_scalar

theorem coeff_formula (f : Point → ℝ) (k : Mode) :
    coeff f k = ((torusPeriod : ℂ)^2)⁻¹ *
      ∫ x in (0 : ℝ)..torusPeriod, ∫ y in (0 : ℝ)..torusPeriod,
        phase (-k) (x,y) * (f (x,y) : ℂ) :=
  cCoeff_formula (fun z => (f z : ℂ)) k

theorem SmoothDatum.coeff_deriv_x {f : Point → ℝ} (h : SmoothDatum f) :
    coeff (fun z => fderiv ℝ f z (1,0)) = dx (coeff f) := by
  have he (z : Point) : fderiv ℝ f z (1,0) = scalar (dx (coeff f)) z := by
    simpa only [h.scalar_coeff, mul_one, mul_zero, add_zero] using
      h.toDatum.2.fderiv_scalar z (1,0)
  simp_rw [he]
  exact h.toDatum.dx.coeff_scalar

theorem SmoothDatum.coeff_deriv_y {f : Point → ℝ} (h : SmoothDatum f) :
    coeff (fun z => fderiv ℝ f z (0,1)) = dy (coeff f) := by
  have he (z : Point) : fderiv ℝ f z (0,1) = scalar (dy (coeff f)) z := by
    simpa only [h.scalar_coeff, mul_one, mul_zero, zero_add] using
      h.toDatum.2.fderiv_scalar z (0,1)
  simp_rw [he]
  exact h.toDatum.dy.coeff_scalar

theorem Datum.coeff_flow_x {a : Field} (ha : Datum a) (k : Mode) :
    coeff (fun z => (flow a z).1) k =
      -Complex.I * (k.2 : ℂ) * a k / (radius k : ℂ) := by
  change coeff (scalar (DSQG.velX a)) k = _
  rw [ha.velX.coeff_scalar, DSQG.velX, Pi.neg_apply, DSQG.dy, DSQG.potential]
  ring

theorem Datum.coeff_flow_y {a : Field} (ha : Datum a) (k : Mode) :
    coeff (fun z => (flow a z).2) k =
      Complex.I * (k.1 : ℂ) * a k / (radius k : ℂ) := by
  change coeff (scalar (DSQG.velY a)) k = _
  rw [ha.velY.coeff_scalar, DSQG.velY, DSQG.dx, DSQG.potential]
  ring

end DSQG
