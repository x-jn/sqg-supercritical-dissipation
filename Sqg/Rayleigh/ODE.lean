/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Static
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integrating factors for a perturbed frequency quotient

A positive constant A bounds the reference first moment. The comparison
radius increases exponentially, and the time integral of its power enters
the lower bound on Hamiltonian distance.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

open Set

variable {β ν A C S t : ℝ}

def moving (A C t : ℝ) : ℝ := C * Real.exp (3*A*t)

def accum (β ν A C t : ℝ) : ℝ :=
  2 * ν * C ^ β / (3 * A * β) * (Real.exp (3 * A * β * t) - 1)

@[simp] theorem moving_zero (A C : ℝ) : moving A C 0 = C := by simp [moving]

@[simp] theorem accum_zero (β ν A C : ℝ) : accum β ν A C 0 = 0 := by simp [accum]

theorem moving_pos (A t : ℝ) (hC : 0 < C) : 0 < moving A C t :=
  mul_pos hC (Real.exp_pos _)

private theorem exp_slope (d t : ℝ) :
    HasDerivAt (fun u => Real.exp (d * u)) (Real.exp (d * t) * d) t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).exp

theorem moving_deriv (A C t : ℝ) :
    HasDerivAt (moving A C) (3 * A * moving A C t) t := by
  have he : 3 * A * moving A C t = C * (Real.exp (3*A*t) * (3*A)) := by
    unfold moving
    ring
  rw [he]
  exact (exp_slope _ _).const_mul C

theorem accum_deriv (ν t : ℝ) (hb : 0 < β) (hA : 0 < A) (hC : 0 < C) :
    HasDerivAt (accum β ν A C) (2 * ν * moving A C t ^ β) t := by
  have hh : 2 * ν * moving A C t ^ β =
      2 * ν * C ^ β / (3 * A * β) * (Real.exp (3 * A * β * t) * (3 * A * β)) := by
    rw [moving, Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul,
      show 3*A*t*β = 3*A*β*t by ring, mul_comm (Real.exp _) _,
      ← mul_assoc, ← mul_assoc _ (3 * A * β) _,
      div_mul_cancel₀ _ (show 3 * A * β ≠ 0 by positivity)]
  rw [hh]
  exact ((exp_slope _ _).sub_const 1).const_mul _

private theorem decreasing_on {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 S))
    (hd : ∀ u ∈ Ioo 0 S, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt F d u) :
    AntitoneOn F (Icc 0 S) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
  · rw [interior_Icc]
    intro u hu
    obtain ⟨_,_,h⟩ := hd u hu
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu
    obtain ⟨d,hd',h⟩ := hd u hu
    rw [h.deriv]
    exact hd'

/-- A pair of differential inequalities is sufficient. No a priori
positive lower bound on the instantaneous denominator is imposed. -/
theorem barrier_ode {D : History} {M' H' : ℝ → ℝ}
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hA : 0 < A) (hC : 0 < C)
    (ha : ∀ u ∈ Icc 0 S, Datum (D u))
    (mc : ContinuousOn (fun u => mass (D u)) (Icc 0 S))
    (hc : ContinuousOn (fun u => ham (D u)) (Icc 0 S))
    (md : ∀ u ∈ Ioo 0 S, HasDerivAt (fun v => mass (D v)) (M' u) u)
    (hd : ∀ u ∈ Ioo 0 S, HasDerivAt (fun v => ham (D v)) (H' u) u)
    (mb : ∀ u ∈ Ioo 0 S, M' u ≤ 2 * A * mass (D u) - 2 * ν * massLoss β (D u))
    (hh : ∀ u ∈ Ioo 0 S, -A * ham (D u) - 2 * ν * hamLoss β (D u) ≤ H' u)
    (hinit : mass (D 0) = C * ham (D 0)) :
    ∀ u ∈ Icc 0 S, mass (D u) ≤ moving A C u * ham (D u) ∧
      Real.exp (-(accum β ν A C u + A*u)) * ham (D 0) ≤ ham (D u) := by
  let R := moving A C
  let I := accum β ν A C
  have hRc : ContinuousOn R (Icc 0 S) :=
    fun t _ => (moving_deriv A C t).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Icc 0 S) :=
    fun t _ => (accum_deriv ν t hb hA hC).continuousAt.continuousWithinAt
  let F := fun u => Real.exp (I u - 2*A*u) * (mass (D u) - R u * ham (D u))
  have hF : AntitoneOn F (Icc 0 S) := by
    refine decreasing_on ((hIc.sub (continuousOn_const.mul continuousOn_id)).rexp.mul
      (mc.sub (hRc.mul hc))) ?_
    intro u hu'
    have hI : HasDerivAt I (2 * ν * R u ^ β) u := accum_deriv ν u hb hA hC
    have hR : HasDerivAt R (3 * A * R u) u := moving_deriv A C u
    have hlin : HasDerivAt (fun v => 2 * A * v) (2*A) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2*A)
    refine ⟨_, ?_, (hI.sub hlin).exp.mul ((md _ hu').sub (hR.mul (hd _ hu')))⟩
    simp only [Pi.sub_apply]
    have hr : 0 < R u := moving_pos A u hC
    have he := Real.exp_pos (I u - 2*A*u)
    have hdis := dispersion (ha u (Ioo_subset_Icc_self hu')) hb hu hr.le
    have hv := mul_le_mul_of_nonneg_left hdis (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hn) he).le
    have hm := mul_le_mul_of_nonneg_left (mb u hu') he.le
    have hH := mul_le_mul_of_nonneg_left (hh u hu') (mul_pos he hr).le
    linarith only [hv, hm, hH]
  have hm : ∀ u ∈ Icc 0 S, mass (D u) ≤ R u * ham (D u) := by
    intro u hu'
    have hzero : F 0 = 0 := by
      simp only [F, R, moving_zero, hinit, sub_self, mul_zero]
    have h := (hF (left_mem_Icc.mpr (hu'.1.trans hu'.2)) hu' hu'.1).trans hzero.le
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))
  let G := fun u => -(Real.exp (I u + A*u) * ham (D u))
  have hG : AntitoneOn G (Icc 0 S) := by
    refine decreasing_on (((hIc.add (continuousOn_const.mul continuousOn_id)).rexp.mul hc).neg) ?_
    intro u hu'
    have hI : HasDerivAt I (2 * ν * R u ^ β) u := accum_deriv ν u hb hA hC
    have hlin : HasDerivAt (fun v => A*v) A u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul A
    refine ⟨_, ?_, ((hI.add hlin).exp.mul (hd _ hu')).neg⟩
    simp only [Pi.add_apply]
    have hr : 0 < R u := moving_pos A u hC
    have he := Real.exp_pos (I u + A*u)
    have hdis := hamLoss_bound (ha u (Ioo_subset_Icc_self hu')) hb hu hr
      (hm u (Ioo_subset_Icc_self hu'))
    have hv := mul_le_mul_of_nonneg_left hdis (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hn) he).le
    have hH := mul_le_mul_of_nonneg_left (hh u hu') he.le
    linarith only [hv, hH]
  intro u hu'
  refine ⟨hm u hu', ?_⟩
  have h := hG (left_mem_Icc.mpr (hu'.1.trans hu'.2)) hu' hu'.1
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  simpa only [G, I, neg_le_neg_iff, accum_zero, mul_zero, add_zero, Real.exp_zero, one_mul] using h

end DSQG.Rayleigh
