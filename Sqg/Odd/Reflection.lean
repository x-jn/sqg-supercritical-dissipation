/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Basic

/-! # Odd reflection for absolutely convergent Fourier series on the square torus -/

@[expose] public section
noncomputable section
namespace DSQG.North

private def rflxPerm : Mode ≃ Mode where
  toFun := flip
  invFun := flip
  left_inv k := by simp [flip]
  right_inv k := by simp [flip]

private theorem rflx_phase (k : Mode) (x : Point) :
    phase (flip k) (reflect x) = phase k x := by
  simp [phase, flip, reflect]

private theorem rflx_reindex {a : Field} (ha : Rapid a) (x : Point) :
    HasSum (fun k => a (flip k) * phase k x) (synth a (reflect x)) := by
  refine (rflxPerm.hasSum_iff.mpr (ha.hasSum_synth (reflect x))).congr_fun fun k => ?_
  change a (flip k) * phase k x = a (flip k) * phase (flip k) (reflect x)
  rw [rflx_phase]

/-- Reflection of the Fourier coefficients acts by reflection of the scalar. -/
theorem anti_scalar {a : Field} (ha : Rapid a) (h : anti a) (x : Point) :
    scalar a (reflect x) = -scalar a x := by
  have he : synth a (reflect x) = -synth a x := by
    apply (rflx_reindex ha x).unique
    exact (ha.hasSum_synth x).neg.congr_fun fun k => by rw [h k, neg_mul]
  rw [scalar, he, Complex.neg_re, scalar]

/-- Reality of the synthesized field gives the converse by Fourier inversion. -/
theorem scalar_anti {a : Field} (ha : Datum a)
    (h : ∀ x, scalar a (reflect x) = -scalar a x) : anti a := by
  let b : Field := fun k => -a (flip k)
  have hb : Summable (fun k => ‖b k‖) := by
    simp only [b, norm_neg]
    exact rflxPerm.summable_iff.mpr ha.2.summable_norm
  have he : synth b = synth a := by
    funext x
    have hs : synth b x = -synth a (reflect x) := by
      apply HasSum.tsum_eq
      exact (rflx_reindex ha.2 x).neg.congr_fun fun k => by simp only [b, neg_mul]
    rw [hs, ha.synth_eq, h x, Complex.ofReal_neg, neg_neg, ha.synth_eq]
  have hba : b = a := by
    rw [← cCoeff_synth_of_summable hb, he, cCoeff_synth ha.2]
  intro k
  exact neg_eq_iff_eq_neg.mp (congrFun hba k)

/-- Both boundary circles of the upper half strip are fixed modulo periods. -/
theorem anti_zero {a : Field} (ha : Rapid a) (h : anti a) (x : Point)
    (hx : x.2 = 0 ∨ x.2 = Real.pi) : scalar a x = 0 := by
  have hp : scalar a (reflect x) = scalar a x := by
    rcases hx with h0 | hπ
    · rw [show reflect x = x by ext <;> simp [reflect, h0]]
    · have he : reflect x + (2 * Real.pi * ((0 : ℤ) : ℝ),
          2 * Real.pi * ((1 : ℤ) : ℝ)) = x := by
        ext <;> simp [reflect, hπ]
        ring
      exact (ha.periodic (reflect x) (0, 1)).symm.trans (congrArg (scalar a) he)
  linarith only [hp, anti_scalar ha h x]

end DSQG.North
