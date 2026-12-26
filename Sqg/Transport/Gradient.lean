/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Transport.Contact
public import Sqg.Transport.Family
public import Sqg.Transport.GradientPDE
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gradient barriers with a time-dependent strain bound

At the selected component the transport term vanishes. Its stretching
term is bounded by the column sum of the velocity derivative times the
maximum component. Positive-time smoothing then uses only the scalar
oscillation in the selected coordinate.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set

variable {a : Field} {f : History} {β ν S s t r M : ℝ} {i : Bool}
  {K w : ℝ → ℝ}

/-- The sum of absolute values of the components of one velocity column. -/
def columnNorm (v : Point) : ℝ := |v.1| + |v.2|

private theorem directional_lower {x v : Point} {G L : ℝ}
    (hgrad : ∀ j, |scalar (partialField j a) x| ≤ |G|) (hL : columnNorm v ≤ L) :
    -L * G^2 ≤ G * directionalValue a x v := by
  have hdir : |directionalValue a x v| ≤ L * |G| := by
    rw [directionalValue]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
    rw [columnNorm, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hgrad false) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hgrad true) (abs_nonneg _))
  have h := mul_le_mul_of_nonneg_left hdir (abs_nonneg G)
  rw [← abs_mul, mul_left_comm, ← pow_two, sq_abs] at h
  simpa only [neg_mul] using (abs_le.mp h).1

private theorem gradient_contact_sign {d B G L W D Z Y : ℝ}
    (hn : 0 ≤ ν) (hB : 0 < B) (hW : 0 ≤ W)
    (hder : 2*B*(d + L*W) ≤ ν*W*Z) (hdir : -L*G^2 ≤ G*D)
    (hdis : Z*G^2 ≤ 2*B*G*Y) :
    2*(W*G)*(d*G + W*(-D - ν*Y)) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2*B by positivity)
  linarith only [mul_le_mul_of_nonneg_right hder (show 0 ≤ 2*W*G^2 by positivity),
    mul_le_mul_of_nonneg_left hdir (show 0 ≤ 4*B*W^2 by positivity),
    mul_le_mul_of_nonneg_left hdis (show 0 ≤ 2*ν*W^2 by positivity)]

/-- The barrier for a differentiated transport equation. In this general
form the velocity and its columns enter through the explicit equation.
Only oscillations up to half length w(r) are needed. -/
theorem transport_gradient_bound {v : ℝ → Point → Point} {A : ℝ → Bool → Point → Point}
    (hb : 0 < β) (hu : β < 2) (hn : 0 ≤ ν) (hst : s ≤ t) (hM : 0 ≤ M)
    (hf : ∀ r ∈ Icc s t, Rapid (f r))
    (hinc : ∀ r ∈ Icc s t, s < r → ∀ j y z, z ∈ Icc 0 (w r) → |axisDiff j (f r) y z| ≤ 2*M)
    (hc : ∀ j, ContinuousOn (fun z : ℝ × Point => scalar (partialField j (f z.1)) z.2)
      (Icc s t ×ˢ periodSquare))
    (hp : ∀ r ∈ Icc s t, ∀ j y, HasDerivWithinAt (fun u => scalar (partialField j (f u)) y)
      (-(fderiv ℝ (scalar (partialField j (f r))) y (v r y)) -
        directionalValue (f r) y (A r j y) -
        ν * scalar (diss β (partialField j (f r))) y) (Icc s t) r)
    (hK : ∀ r ∈ Icc s t, ∀ j y, columnNorm (A r j y) ≤ K r)
    (hw : ContinuousOn w (Icc s t)) (hws : w s = 0)
    (hwd : ∀ r ∈ Icc s t, s < r → 0 < w r ∧ ∃ d, HasDerivWithinAt w d (Icc s t) r ∧
      2 * balNorm (β/2) * (d + K r * w r) ≤ ν * w r * (w r ^ 2)⁻¹ ^ (β/2))
    (i : Bool) (x : Point) :
    w t * |scalar (partialField i (f t)) x| ≤ 4*M := by
  let G := fun j r y => (w r * scalar (partialField j (f r)) y)^2
  have hmax : G i t x ≤ (4*M)^2 := by
    refine finite_comparison_on_square (G := G) hst ?_ ?_ ?_ ?_ i x
    · intro j
      have hwc : ContinuousOn (fun z : ℝ × Point => w z.1) (Icc s t ×ˢ periodSquare) :=
        hw.comp continuousOn_fst (fun _ hz => hz.1)
      exact (hwc.mul (hc j)).pow 2
    · intro j u hu' y
      obtain ⟨z, hz, hzy⟩ := ((hf u hu').partialField j).exists_in_square y
      exact ⟨z,hz,by simp only [G, hzy]⟩
    · intro j u hu' hsu y hhi hm
      obtain ⟨hw0,d,hd,hrate⟩ := hwd u hu' hsu
      have hgr (k : Bool) (z : Point) : |scalar (partialField k (f u)) z| ≤
          |scalar (partialField j (f u)) y| := by
        have h := sq_le_sq.mp (hm k z)
        rw [abs_mul, abs_mul, abs_of_pos hw0] at h
        exact (mul_le_mul_iff_right₀ hw0).mp h
      have hlarge : 4*M ≤ w u * |scalar (partialField j (f u)) y| := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow (w u), sq_abs, ← mul_pow]
        exact hhi.le
      have hdis := (hf u hu').diss_partial_product hb hu hw0 hM
        (hinc u hu' hsu j) (hgr j) hlarge
      have hdir := directional_lower (fun k => hgr k y) (hK u hu' j y)
      have hB : 0 < balNorm (β/2) := balNorm_pos ⟨by linarith, by linarith⟩
      have hP := hp u hu' j y
      rw [fderiv_at_abs_max (hgr j), show ∀ z : Point, (0 : Point →L[ℝ] ℝ) z = 0 from fun _ => rfl,
        neg_zero, zero_sub] at hP
      refine ⟨_, ?_, (hd.fun_mul hP).fun_pow 2⟩
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        gradient_contact_sign hn hB hw0.le hrate hdir hdis
    · intro j y
      simpa only [G,hws,zero_mul,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (4*M)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, ← mul_pow]
  exact hmax

/-- Application to SQG for every admissible barrier. -/
theorem Solves.gradient_weighted (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 ≤ ν) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S)
    (hM : ∀ y, |scalar (f s) y| ≤ M)
    (hK : ∀ r ∈ Icc s t, ∀ j y, columnNorm (flowColumn (f r) j y) ≤ K r)
    (hw : ContinuousOn w (Icc s t)) (hws : w s = 0)
    (hwd : ∀ r ∈ Icc s t, s < r → 0 < w r ∧ ∃ d, HasDerivWithinAt w d (Icc s t) r ∧
      2 * balNorm (β/2) * (d + K r * w r) ≤ ν * w r * (w r ^ 2)⁻¹ ^ (β/2))
    (i : Bool) (x : Point) :
    w t * |scalar (partialField i (f t)) x| ≤ 4*M := by
  have hst' : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs ht
  have hMn := (abs_nonneg _).trans (hM x)
  refine transport_gradient_bound (v := fun u => flow (f u)) (A := fun u => flowColumn (f u))
    hb (by linarith) hn hst hMn (fun _ hu' => hf.rapid.atTime (hst' hu')) ?_
    (fun j => (hf.partial_continuous hb hu j).mono (Set.prod_mono hst' (subset_univ _)))
    (fun _ hu' j y => (hf.partial_transport hb hu (hst' hu') j y).mono hst')
    hK hw hws hwd i x
  intro u hu' _ j y z _
  have hh (q : Point) : |scalar (f u) q| ≤ M :=
    abs_le.mpr (hf.range_principle hb hu hn hs hu'.1 (hst' hu').2
      (fun y => abs_le.mp (hM y)) q)
  rw [axisDiff,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hh _) (hh _))

end DSQG
