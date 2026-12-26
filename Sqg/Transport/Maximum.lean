/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Comparison
public import Sqg.Transport.Gap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Maximum principle and uniform exponential decay

The spatial maximum calculation is applied to both signs and to the
time-weighted square. The rate depends only on the power, the fixed period
and the viscosity. The initial amplitude is unrestricted.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter

variable {a : Field} {β ν S s t M : ℝ} {f : History}

theorem scalar_neg (a : Field) (x : Point) : scalar (-a) x = -scalar a x := by
  simp only [scalar, synth, Pi.neg_apply, neg_mul, tsum_neg, Complex.neg_re]

theorem diss_neg (β : ℝ) (a : Field) : diss β (-a) = -diss β a := by
  funext k
  simp only [diss, Pi.neg_apply, mul_neg]

theorem Rapid.neg_field (ha : Rapid a) : Rapid (-a) :=
  fun m => by simpa only [Pi.neg_apply, norm_neg] using ha m

theorem Datum.neg_field (ha : Datum a) : Datum (-a) := by
  refine ⟨⟨by simp [ha.1.1], fun k => ?_⟩, ha.2.neg_field⟩
  simp only [Pi.neg_apply, ha.1.2, star_neg]

/-- Both positive and negative extrema obey the same bound after multiplying by θ. -/
theorem Datum.diss_product_at_abs_max (ha : Datum a) (hb : 0 < β) (hu : β < 2)
    {x : Point} (hm : ∀ y, |scalar a y| ≤ |scalar a x|) :
    torusDamping β * (scalar a x)^2 ≤ scalar a x * scalar (DSQG.diss β a) x := by
  rcases le_total 0 (scalar a x) with h | h
  · have hpositive := ha.diss_at_abs_max hb hu (x := x) (fun y =>
      (hm y).trans_eq (abs_of_nonneg h))
    linarith only [mul_le_mul_of_nonneg_left hpositive h]
  · have hnegative := ha.neg_field.diss_at_abs_max hb hu (x := x) (fun y => by
      rw [scalar_neg, scalar_neg, abs_neg]; exact (hm y).trans_eq (abs_of_nonpos h))
    rw [scalar_neg, diss_neg, scalar_neg] at hnegative
    linarith only [mul_le_mul_of_nonneg_left hnegative (neg_nonneg.mpr h)]

theorem fderiv_at_abs_max {g : Point → ℝ} {x : Point}
    (hm : ∀ y, |g y| ≤ |g x|) : fderiv ℝ g x = 0 := by
  rcases le_total 0 (g x) with h | h
  · have hx : IsLocalMax g x := Eventually.of_forall fun y =>
      (le_abs_self _).trans ((hm y).trans_eq (abs_of_nonneg h))
    exact hx.fderiv_eq_zero
  · have hx : IsLocalMin g x := Eventually.of_forall fun y => by
      have hy := (neg_le_abs _).trans ((hm y).trans_eq (abs_of_nonpos h))
      exact neg_le_neg_iff.mp hy
    exact hx.fderiv_eq_zero

/-- Every interval initially containing the range still contains it later. -/
theorem Solves.range_principle (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 ≤ ν) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S) {L U : ℝ}
    (hinit : ∀ y, scalar (f s) y ∈ Icc L U) (x : Point) :
    scalar (f t) x ∈ Icc L U := by
  have hst' : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs ht
  have hc := hf.scalar_on_square.mono (Set.prod_mono hst' (Subset.refl periodSquare))
  have hu' : β < 2 := by linarith
  constructor
  · apply neg_le_neg_iff.mp
    refine comparison_on_square (G := fun r y => -scalar (f r) y) hst hc.neg
      ?_ ?_ (fun y => neg_le_neg (hinit y).1) x
    · intro r hr y
      obtain ⟨z, hz, hzy⟩ := (hf.rapid.atTime (hst' hr)).exists_in_square y
      exact ⟨z, hz, congrArg Neg.neg hzy⟩
    · intro r hr y hm
      have hl : IsLocalMin (scalar (f r)) y := Eventually.of_forall fun z =>
        neg_le_neg_iff.mp (hm z)
      have hd := ((hf.transport hb hu (hst' hr) y).mono hst').neg
      rw [hl.fderiv_eq_zero, show ∀ z : Point, (0 : Point →L[ℝ] ℝ) z = 0 from fun _ => rfl, neg_zero, zero_sub, neg_neg] at hd
      have hq := (hf.rapid.atTime (hst' hr)).neg_field.diss_at_max hb hu' (x := y)
        (fun z => by simpa only [scalar_neg] using hm z)
      rw [diss_neg, scalar_neg, neg_nonneg] at hq
      exact ⟨_, mul_nonpos_of_nonneg_of_nonpos hn hq, hd⟩
  · refine comparison_on_square (G := fun r => scalar (f r)) hst hc
      (fun r hr => (hf.rapid.atTime (hst' hr)).exists_in_square) ?_ (fun y => (hinit y).2) x
    intro r hr y hm
    have hl : IsLocalMax (scalar (f r)) y := Eventually.of_forall hm
    have hd := (hf.transport hb hu (hst' hr) y).mono hst'
    rw [hl.fderiv_eq_zero, show ∀ z : Point, (0 : Point →L[ℝ] ℝ) z = 0 from fun _ => rfl, neg_zero, zero_sub] at hd
    have hq := (hf.rapid.atTime (hst' hr)).diss_at_max hb hu' hm
    exact ⟨_, neg_nonpos.mpr (mul_nonneg hn hq), hd⟩

/-- Bound the growth of a weighted square at any spatial contact. -/
private theorem Solves.damped_contact (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 ≤ ν) (s : ℝ) (ht : t ∈ Icc 0 S) {x : Point}
    (hm : ∀ y, |scalar (f t) y| ≤ |scalar (f t) x|) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt
      (fun r => (Real.exp (ν * torusDamping β * (r-s)) * scalar (f r) x)^2) d (Icc 0 S) t := by
  have ha : Datum (f t) := ⟨hf.reality t ht, hf.rapid.atTime ht⟩
  have hl := ha.diss_product_at_abs_max hb (by linarith) hm
  have hd := hf.transport hb hu ht x
  rw [fderiv_at_abs_max hm, show ∀ z : Point, (0 : Point →L[ℝ] ℝ) z = 0 from fun _ => rfl, neg_zero, zero_sub] at hd
  have he := (((hasDerivWithinAt_id t (Icc 0 S)).sub_const s).const_mul
    (ν * torusDamping β)).exp
  refine ⟨_, ?_, (he.fun_mul hd).fun_pow 2⟩
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  linarith only [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2 * (Real.exp (ν * torusDamping β * (t - s)))^2 * ν by positivity)]

/-- Uniform L∞ damping, with a constant independent of the initial field.
The estimate starts at any s in the interval, including s = 0. -/
theorem Solves.max_decay (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 ≤ ν) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S)
    (hinit : ∀ y, |scalar (f s) y| ≤ M) (x : Point) :
    |scalar (f t) x| ≤ M * Real.exp (-(ν * torusDamping β * (t - s))) := by
  have hst' : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs ht
  let w := fun r => Real.exp (ν * torusDamping β * (r - s))
  let G := fun r y => (w r * scalar (f r) y)^2
  have hw (r : ℝ) : 0 < w r := Real.exp_pos _
  have hmax : G t x ≤ M^2 := by
    refine comparison_on_square (G := G) hst ?_ ?_ ?_ ?_ x
    · have hc := hf.scalar_on_square.mono (Set.prod_mono hst' (Subset.refl periodSquare))
      have hwc : Continuous (fun z : ℝ × Point => w z.1) := by unfold w; fun_prop
      exact (hwc.continuousOn.mul hc).pow 2
    · intro r hr y
      obtain ⟨z, hz, hzy⟩ := (hf.rapid.atTime (hst' hr)).exists_in_square y
      exact ⟨z, hz, by simp only [G, hzy]⟩
    · intro r hr y hm
      have hq : ∀ z, |scalar (f r) z| ≤ |scalar (f r) y| := by
        intro z
        have hzy := sq_le_sq.mp (hm z)
        rw [abs_mul, abs_mul, abs_of_pos (hw r)] at hzy
        exact (mul_le_mul_iff_right₀ (hw r)).mp hzy
      obtain ⟨d, hd, hder⟩ := hf.damped_contact hb hu hn s (hst' hr) hq
      exact ⟨d, hd, hder.mono hst'⟩
    · intro y
      simp only [G, w, sub_self, mul_zero, Real.exp_zero, one_mul]
      exact sq_le_sq.mpr ((hinit y).trans (le_abs_self _))
  have he := abs_le_of_sq_le_sq hmax ((abs_nonneg _).trans (hinit x))
  rw [abs_mul, abs_of_pos (hw t)] at he
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀' (hw t)).mpr he

/-- In particular the physical L∞ maximum principle holds through the endpoint. -/
theorem Solves.max_principle (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 ≤ ν) (ht : t ∈ Icc 0 S) (hinit : ∀ y, |scalar a y| ≤ M) (x : Point) :
    |scalar (f t) x| ≤ M := by
  refine abs_le.mpr (hf.range_principle hb hu hn le_rfl ht.1 ht.2 ?_ x)
  intro y
  rw [hf.initial]
  exact abs_le.mp (hinit y)

end DSQG
