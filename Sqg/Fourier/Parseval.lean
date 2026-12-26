/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Inversion

/-!
# Products and quadratic energies

Convolution below is an absolutely convergent sum. Its zero coefficient
identifies the mass and Hamiltonian with normalized physical integrals.
-/

@[expose] public section
noncomputable section
namespace DSQG

variable {a b : Field}

private def pairs : Mode × Mode ≃ Mode × Mode where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨p,q⟩; simp

theorem Rapid.summable_product (ha : Rapid a) (hb : Rapid b) (k : Mode) :
    Summable (fun p : Mode => a p * b (k-p)) := by
  have hp := summable_mul_of_summable_norm (f := a) (g := b) ha.summable_norm hb.summable_norm
  exact ((pairs.summable_iff.mpr hp).prod_factor k)

theorem cCoeff_synth_mul (ha : Rapid a) (hb : Rapid b) (k : Mode) :
    cCoeff (fun x => synth a x * synth b x) k = ∑' p, a p * b (k-p) := by
  let c : Field := fun l => ∑' p, a p * b (l-p)
  have hp := summable_mul_of_summable_norm (f := a) (g := b) ha.summable_norm hb.summable_norm
  have hc : Summable c := (pairs.summable_iff.mpr hp).prod
  have he : (fun x => synth a x * synth b x) = synth c := by
    funext x
    have hs : Summable (fun z : Mode × Mode =>
        a z.1 * phase z.1 x * (b z.2 * phase z.2 x)) := by
      refine summable_mul_of_summable_norm (f := fun p => a p * phase p x)
        (g := fun q => b q * phase q x) ?_ ?_
      · simpa only [norm_mul,norm_phase,mul_one] using ha.summable_norm
      · simpa only [norm_mul,norm_phase,mul_one] using hb.summable_norm
    have h := pairs.hasSum_iff.mpr ((ha.hasSum_synth x).mul (hb.hasSum_synth x) hs)
    have hf : HasSum (fun l => c l * phase l x) (synth a x * synth b x) := by
      refine h.prod_fiberwise (fun l => ?_)
      refine (((ha.summable_product hb l).hasSum).mul_right _).congr_fun (fun p => ?_)
      change a p * phase p x * (b (l-p) * phase (l-p) x) =
        a p * b (l-p) * phase l x
      have hphase : phase l x = phase p x * phase (l-p) x := by
        simpa only [add_sub_cancel] using phase_add p (l-p) x
      rw [hphase]
      ring
    exact hf.tsum_eq.symm
  rw [he, cCoeff_synth_of_summable hc.norm]

theorem Datum.coeff_scalar_mul (ha : Datum a) (hb : Datum b) (k : Mode) :
    coeff (fun x => scalar a x * scalar b x) k = ∑' p, a p * b (k-p) := by
  simp only [coeff, Complex.ofReal_mul, ← ha.synth_eq, ← hb.synth_eq]
  exact cCoeff_synth_mul ha.2 hb.2 k

theorem Datum.parseval (ha : Datum a) :
    cellMean (fun x => scalar a x ^ 2) = mass a := by
  apply Complex.ofReal_injective
  rw [← coeff_zero]
  simp only [pow_two (scalar a _), ha.coeff_scalar_mul ha, zero_sub, ha.1.2, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, mass, energy, one_mul, Complex.ofReal_tsum]

theorem Datum.hamiltonian (ha : Datum a) :
    cellMean (fun x => scalar (DSQG.potential a) x * scalar a x) = ham a := by
  apply Complex.ofReal_injective
  rw [← coeff_zero, ha.potential.coeff_scalar_mul ha, ham, energy, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [zero_sub, ha.1.2, Complex.star_def, DSQG.potential, div_eq_mul_inv,
    mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
    Complex.ofReal_inv, mul_comm]

theorem SmoothDatum.parseval {f : Point → ℝ} (hf : SmoothDatum f) :
    cellMean (fun x => f x ^ 2) = mass (coeff f) := by
  simpa only [hf.scalar_coeff] using hf.toDatum.parseval

end DSQG
