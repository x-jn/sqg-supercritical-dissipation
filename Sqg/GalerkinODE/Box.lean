/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Spectrum
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite real vector field for the box Galerkin approximation

The coordinate space has one complex coordinate for every mode in the box.
The projection onto real, zero-mean fields is real-linear. Applying the same
projection to the derivative gives the exact Galerkin equation, since its
right hand side has conjugate symmetry and zero mean on that subspace.
-/

@[expose] public section
noncomputable section
namespace DSQG.GalerkinODE

open Set

def box (n : ℕ) : Finset Mode :=
  (Finset.Icc (-(n : ℤ)) n).product (Finset.Icc (-(n : ℤ)) n)

theorem mem_box {n : ℕ} {k : Mode} : k ∈ box n ↔ inBox n k := by
  simp [box, inBox, abs_le]

theorem inBox_neg_iff {n : ℕ} {k : Mode} : inBox n (-k) ↔ inBox n k := by
  simp [inBox]

theorem outside_zero {n : ℕ} {a : Field} (ha : cut n a = a) {k : Mode}
    (hk : k ∉ box n) : a k = 0 := by
  have h := congrFun ha k
  simpa [cut, mt mem_box.mpr hk] using h.symm

theorem adv_box {n : ℕ} {a : Field} (ha : cut n a = a) (k : Mode) :
    adv a a k = ∑ p ∈ box n, interaction a a k p := by
  apply tsum_eq_sum
  intro p hp
  simp [interaction, outside_zero ha hp]

theorem radius_neg_eq (p : Mode) : radius (-p) = radius p := by
  simp [radius]

theorem coupling_neg_neg (p q : Mode) : coupling (-p) (-q) = coupling p q := by
  simp [coupling, radius_neg_eq, wedge]

theorem coupling_neg_self (p : Mode) : coupling p (-p) = 0 := by
  have h : wedge p (-p) = 0 := by
    simp only [wedge, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ring
  simp [coupling, h]

theorem interaction_neg {a : Field} (ha : RealMeanZero a) (k p : Mode) :
    interaction a a (-k) (-p) = star (interaction a a k p) := by
  have hd : -k - -p = -(k - p) := by rw [neg_sub_neg, neg_sub]
  simp only [interaction, hd, coupling_neg_neg, ha.2]
  simp [star_mul, mul_comm, mul_left_comm]

theorem adv_real {a : Field} (ha : RealMeanZero a) : RealMeanZero (adv a a) := by
  constructor
  · simp [adv, interaction, coupling_neg_self]
  · intro k
    unfold adv
    rw [← (Equiv.neg Mode).tsum_eq (interaction a a (-k))]
    change (∑' p, interaction a a (-k) (-p)) =
      Complex.conjCLE (∑' p, interaction a a k p)
    rw [Complex.conjCLE.map_tsum]
    exact tsum_congr fun p => interaction_neg ha k p

theorem rhs_real {a : Field} (ha : RealMeanZero a) (β ν : ℝ) :
    RealMeanZero (rhs β ν a) := by
  obtain ⟨hzero, hneg⟩ := adv_real ha
  constructor
  · simp [rhs, hzero, ha.1]
  · intro k
    simp [rhs, hneg, ha.2, decayRate, radius_neg_eq, star_mul, mul_comm]

abbrev Space (n : ℕ) := (↥(box n) → ℂ)

def restrict (n : ℕ) (a : Field) : Space n := fun i => a i.val

def read (n : ℕ) (k : Mode) : Space n →L[ℝ] ℂ :=
  if h : k ∈ box n then ContinuousLinearMap.proj ⟨k,h⟩ else 0

theorem read_restrict (n : ℕ) (a : Field) (k : Mode) :
    read n k (restrict n a) = cut n a k := by
  by_cases h : k ∈ box n
  · simp [read, restrict, h, cut, mem_box.mp h]
  · simp [read, h, cut, mt mem_box.mpr h]

def project (n : ℕ) (k : Mode) : Space n →L[ℝ] ℂ :=
  if k = 0 then 0 else (2 : ℝ)⁻¹ •
    (read n k + Complex.conjCLE.toContinuousLinearMap.comp (read n (-k)))

def field {n : ℕ} (x : Space n) : Field := fun k => project n k x

theorem field_apply {n : ℕ} (x : Space n) (k : Mode) (h : k ≠ 0) :
    field x k = (read n k x + star (read n (-k) x)) / 2 := by
  simp [field, project, h, Complex.real_smul, div_eq_inv_mul, mul_add]

theorem field_real {n : ℕ} (x : Space n) : RealMeanZero (field x) := by
  constructor
  · simp [field, project]
  · intro k
    by_cases h : k = 0
    · simp [h, field, project]
    · rw [field_apply x _ (neg_ne_zero.mpr h), field_apply x _ h]
      simp [star_div₀, add_comm]

theorem field_support {n : ℕ} (x : Space n) : cut n (field x) = field x := by
  funext k
  by_cases hk : inBox n k
  · simp [cut, hk]
  · have hk' : ¬inBox n (-k) := mt inBox_neg_iff.mp hk
    have h : k ≠ 0 := by
      intro h
      apply hk
      simp [inBox, h]
    simp [cut, hk, field_apply x _ h, read, mt mem_box.mp hk, mt mem_box.mp hk']

theorem field_restrict (n : ℕ) {a : Field} (ha : RealMeanZero a) :
    field (restrict n a) = cut n a := by
  funext k
  by_cases h : k = 0
  · simp [h, field, project, cut, ha.1]
  rw [field_apply _ _ h, read_restrict, read_restrict]
  by_cases hk : inBox n k
  · simp [cut, inBox_neg_iff, hk, ha.2]
  · simp [cut, inBox_neg_iff, hk]

def vector (β ν : ℝ) (n : ℕ) (x : Space n) : Space n :=
  restrict n (rhs β ν (field x))

theorem field_vector (β ν : ℝ) (n : ℕ) (x : Space n) :
    field (vector β ν n x) = cut n (rhs β ν (field x)) :=
  field_restrict n (rhs_real (field_real x) β ν)

theorem vector_smooth (β ν : ℝ) (n : ℕ) : ContDiff ℝ 1 (vector β ν n) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun x : Space n => rhs β ν (field x) i.val)
  simp only [rhs, adv_box (field_support _), interaction, field]
  apply ContDiff.sub
  · apply ContDiff.sum
    intro p _
    exact (contDiff_const.mul (project n p).contDiff).mul (project n (i.val - p)).contDiff
  · exact contDiff_const.mul (project n i.val).contDiff

end DSQG.GalerkinODE
