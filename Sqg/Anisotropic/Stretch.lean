/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Basic
public import Sqg.Synthesis.Classical
public import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-!
# A short vertical period in the physical initial datum

The vertical change of variables is an integer covering of the torus. Fourier
inversion identifies all coefficients, including those outside the image
lattice. No decay is inferred from the covering itself.
-/

@[expose] public section
noncomputable section

namespace DSQG.Anisotropic
open scoped ContDiff

variable {L : ℕ} {F : Point → ℝ} {A M β ν : ℝ}

/-- A positive integer covering in the vertical variable. -/
def stretchMode (L : ℕ) (k : Mode) : Mode := (k.1, (L : ℤ) * k.2)

theorem stretchMode_injective (hL : 0 < L) : Function.Injective (stretchMode L) := by
  intro i j h
  refine Prod.ext ?_ ?_
  · have hx := congrArg Prod.fst h
    exact hx
  exact mul_left_cancel₀ (show (L : ℤ) ≠ 0 by positivity) (congrArg Prod.snd h)

/-- Extension by zero to the physical Fourier lattice. -/
def stretchField (L : ℕ) (A : ℝ) (a : Field) : Field :=
  Function.extend (stretchMode L) (fun k => (A : ℂ) * a k) 0

theorem stretchField_on (hL : 0 < L) (A : ℝ) (a : Field) (k : Mode) :
    stretchField L A a (stretchMode L k) = (A : ℂ) * a k :=
  (stretchMode_injective hL).extend_apply _ _ k

theorem stretchField_off (A : ℝ) (a : Field) {k : Mode} (hk : k ∉ Set.range (stretchMode L)) :
    stretchField L A a k = 0 :=
  Function.extend_apply' _ _ k hk

private theorem phase_stretch (L : ℕ) (k : Mode) (x : Point) :
    phase (stretchMode L k) x = phase k (x.1,(L : ℝ) * x.2) := by
  simp only [phase, stretchMode]
  congr 1
  push_cast
  ring

/-- Exact coefficient law for an amplitude and an integer vertical stretch. -/
theorem stretch_coeff (hF : SmoothDatum F) (hL : 0 < L) (A : ℝ) :
    coeff (fun x => A * F (x.1, (L : ℝ) * x.2)) = stretchField L A (coeff F) := by
  have hi := stretchMode_injective hL
  have hsum : Summable (fun k => ‖stretchField L A (coeff F) k‖) := by
    refine (hi.summable_iff (f := fun k => ‖stretchField L A (coeff F) k‖) ?_).mp ?_
    · intro k hk
      rw [stretchField_off A _ hk, norm_zero]
    · simpa only [Function.comp_def, stretchField_on hL, norm_mul] using
        (hF.toDatum.2.summable_norm.mul_left ‖(A : ℂ)‖)
  have hx : (fun x : Point => ((A * F (x.1, (L : ℝ) * x.2) : ℝ) : ℂ)) =
      synth (stretchField L A (coeff F)) := by
    funext x
    have hs := hF.toDatum.2.hasSum_synth (x.1, (L : ℝ) * x.2)
    rw [hF.toDatum.synth_eq, hF.scalar_coeff] at hs
    rw [Complex.ofReal_mul, synth]
    symm
    apply HasSum.tsum_eq
    refine (hi.hasSum_iff (f := fun k => stretchField L A (coeff F) k * phase k x) ?_).mp ?_
    · intro k hk
      rw [stretchField_off A _ hk, zero_mul]
    · simpa only [Function.comp_def, stretchField_on hL, phase_stretch, mul_assoc] using
        (hs.mul_left (A : ℂ))
  rw [coeff, hx, cCoeff_synth_of_summable hsum]

theorem stretch_smooth (hF : SmoothDatum F) (hL : 0 < L) (A : ℝ) :
    SmoothDatum (fun x => A * F (x.1, (L : ℝ) * x.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ (fun x : Point => (x.1, (L : ℝ) * x.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact contDiff_const.mul (hF.smooth.comp h)
  · intro x k
    have hx : ((x + (torusPeriod * k.1, torusPeriod * k.2)).1,
        (L : ℝ) * (x + (torusPeriod * k.1, torusPeriod * k.2)).2) =
        (x.1, (L : ℝ) * x.2) +
          (torusPeriod * (stretchMode L k).1, torusPeriod * (stretchMode L k).2) := by
      ext
      · rfl
      · simp only [Prod.snd_add, stretchMode]
        push_cast
        ring
    dsimp only
    rw [hx, hF.periodic]
  · apply Complex.ofReal_injective
    rw [← coeff_zero, stretch_coeff hF hL A, Complex.ofReal_zero]
    have h := stretchField_on hL A (coeff F) 0
    simpa only [show stretchMode L 0 = 0 by simp [stretchMode], hF.toDatum.1.1,
      mul_zero] using h

theorem width_stretch (hL : 0 < L) (k : Mode) :
    width L (stretchMode L k) = width 1 k := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  simp only [width, stretchMode, Int.cast_mul, Int.cast_natCast, Nat.cast_one, div_one,
    abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne']

private theorem seed_stretch (hL : 0 < L) (A : ℝ) {a : Field}
    (ha : ∀ k : Mode, k.2 = 0 → a k = 0) (k : Mode) :
    seed L (stretchMode L k) * ‖stretchField L A a (stretchMode L k)‖ =
      |A| * ((width 1 k + 1) * width 1 k ^ 5 * Real.exp (width 1 k) * ‖a k‖) := by
  rw [stretchField_on hL]
  by_cases h : k.2 = 0
  · simp [ha _ h]
  · have hs : (stretchMode L k).2 ≠ 0 :=
      mul_ne_zero (show (L : ℤ) ≠ 0 by positivity) h
    rw [seed, factor, ite_eq_right hs, width_stretch hL, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring

/-- Every finite weighted sum has exactly the corresponding preimage sum.
The assumption on the zero vertical frequency removes the slow part of the weight. -/
theorem stretch_sum (hF : SmoothDatum F) (hL : 0 < L) (A : ℝ)
    (ha : ∀ k : Mode, k.2 = 0 → coeff F k = 0) (s : Finset Mode) :
    ∑ k ∈ s, seed L k * ‖coeff (fun x => A * F (x.1, (L : ℝ) * x.2)) k‖ =
      |A| * ∑ k ∈ s.preimage (stretchMode L) (stretchMode_injective hL).injOn,
        (width 1 k + 1) * width 1 k ^ 5 * Real.exp (width 1 k) * ‖coeff F k‖ := by
  rw [stretch_coeff hF hL, ← Finset.sum_preimage (stretchMode L) s
    (stretchMode_injective hL).injOn
    (fun k => seed L k * ‖stretchField L A (coeff F) k‖) ?_, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun k _ => seed_stretch hL A ha k
  · intro k _ hk
    rw [stretchField_off A _ hk, norm_zero, mul_zero]

/-- Preparation of the unforced datum is uniform in the covering degree.
The covering is applied to the physical function before taking Fourier coefficients. -/
theorem stretch_prepared (hF : SmoothDatum F)
    (ha : ∀ k : Mode, k.2 = 0 → coeff F k = 0)
    (hM : 1 ≤ M)
    (hs : ∀ s : Finset Mode, (∑ k ∈ s,
      (width 1 k + 1) * width 1 k ^ 5 * Real.exp (width 1 k) * ‖coeff F k‖) ≤ M)
    (hL : 2 ≤ L) (hn : 0 < ν)
    (hA : |A| ≤ speed β ν L / (2 ^ 50 * M)) :
    SmoothDatum (fun x => A * F (x.1, (L : ℝ) * x.2)) ∧
    Prepared β ν L (coeff (fun x => A * F (x.1, (L : ℝ) * x.2))) := by
  have hL' : 0 < L := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hL
  refine ⟨stretch_smooth hF hL' A, ?_, ?_⟩
  · intro k hk
    rw [stretch_coeff hF hL'] at hk
    have hr : k ∈ Set.range (stretchMode L) :=
      Classical.byContradiction fun h => hk (stretchField_off A _ h)
    obtain ⟨j, rfl⟩ := hr
    exact ⟨j.2, rfl⟩
  · intro s
    rw [stretch_sum hF hL' A ha]
    have hp : 0 < speed β ν L :=
      mul_pos hn (Real.rpow_pos_of_pos (by positivity) _)
    have hm : 0 < M := zero_lt_one.trans_le hM
    refine (mul_le_mul_of_nonneg_left (hs _) (abs_nonneg A)).trans_lt ?_
    have hsmall : |A| * M ≤ speed β ν L / 2 ^ 50 := by
      apply (le_div_iff₀ hm).mp
      rwa [div_div]
    refine hsmall.trans_lt ?_
    exact div_lt_div_of_pos_left hp (by norm_num) (by norm_num)

end DSQG.Anisotropic
