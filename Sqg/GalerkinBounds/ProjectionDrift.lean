/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Projection

/-!
# Lower control of projected mass up to a possible singularity

The loss of projected mass on a time interval of length h is bounded by
C (R+1) h. Here C uses only the initial mass, the initial scalar bound
and viscosity. The quantity corrected by this loss is monotone in time.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology
namespace GalerkinBounds

def projectionWeight (R : ℕ) (k : Mode) : ℝ := if inBox R k then 1 else 0

def projectedMass (R : ℕ) (a : Field) : ℝ := energy (projectionWeight R) a

theorem projectionWeight_le (R : ℕ) (k : Mode) : |projectionWeight R k| ≤ weight 0 k := by
  unfold projectionWeight
  split <;> simp [weight]

theorem mass_pos (a : Field) : 0 ≤ mass a :=
  tsum_nonneg (fun _ => mul_nonneg zero_le_one (sq_nonneg _))

theorem projected_eq (R : ℕ) (a : Field) : projectedMass R a = mass (cut R a) := by
  apply tsum_congr
  intro k
  by_cases h : inBox R k <;> simp [projectionWeight,cut,h]

theorem projected_le {a : Field} (ha : Rapid a) (R : ℕ) : projectedMass R a ≤ mass a := by
  rw [projected_eq]
  simpa only [mass,sob,weight,pow_zero,one_pow] using sob_cut_le ha 0 R

private theorem projection_loss {a : Field} {β : ℝ} (ha : Rapid a)
    (hb : 0 < β) (hu : β ≤ 1) (R : ℕ) :
    energy (fun k => projectionWeight R k * radius k ^ β) a ≤
      2 * ((R:ℝ)+1) * mass a := by
  have hs : Summable (fun k => 1 * ‖a k‖^2) :=
    ha.energy_series (w := fun _ => 1) (m := 0) (by simp [weight])
  unfold mass energy
  rw [← hs.tsum_mul_left]
  apply Summable.tsum_le_tsum _ (ha.loss_series hb hu (projectionWeight_le R)) (hs.mul_left _)
  intro k
  rw [one_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases h : inBox R k
  · rw [projectionWeight,ite_eq_left h,one_mul]
    have hx : |(k.1 : ℝ)| ≤ (R:ℝ) := by exact_mod_cast h.1
    have hy : |(k.2 : ℝ)| ≤ (R:ℝ) := by exact_mod_cast h.2
    have hr : radius k ≤ 2 * (R:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [radius_sq]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at h1 h2
      nlinarith only [h1,h2,sq_nonneg (R:ℝ)]
    linarith only [radius_pow_bound hb hu k,hr]
  · rw [projectionWeight,ite_eq_right h,zero_mul]
    positivity

def projectionSpeed (a : Field) (M ν : ℝ) : ℝ := 4 * (M + ν) * mass a

theorem projectionSpeed_nonneg (a : Field) {M ν : ℝ} (hM : 0 ≤ M) (hn : 0 ≤ ν) :
    0 ≤ projectionSpeed a M ν :=
  mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hM hn)) (mass_pos _)

def correctedMass (C T : ℝ) (R : ℕ) (f : History) (t : ℝ) : ℝ :=
  projectedMass R (f t) + C * ((R:ℝ)+1) * (t-T)

end GalerkinBounds
open GalerkinBounds

variable {a : Field} {β ν S T M : ℝ} {f : History}

theorem Solves.correctedMass_mono (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hM : 0 ≤ M) (hmax : ∀ x, |scalar a x| ≤ M) (T : ℝ) (R : ℕ) :
    MonotoneOn (correctedMass (projectionSpeed a M ν) T R f) (Icc 0 S) := by
  let C := projectionSpeed a M ν
  have hd (s : ℝ) (hs : s ∈ Ioo 0 S) :
      ∃ d : ℝ, HasDerivAt (correctedMass C T R f) d s ∧ 0 ≤ d := by
    have hsc := Ioo_subset_Icc_self hs
    have ha := hf.datum_at hsc
    have hw := projection_work ha hM (hf.max_principle hb hu hn.le hsc hmax) R
    have he : (∑' k, projectionWeight R k * pair (f s k) (adv (f s) (f s) k)) =
        ∑' k, pair (cut R (f s) k) (adv (f s) (f s) k) := by
      apply tsum_congr
      intro k
      by_cases h : inBox R k <;> simp [projectionWeight,cut,h,pair]
    rw [← he] at hw
    have hl := mul_le_mul_of_nonneg_left (projection_loss ha.2 hb hu R) hn.le
    have hm := mul_le_mul_of_nonneg_left (hf.mass_le hb hu hn hsc)
      (by positivity : 0 ≤ 4 * (M + ν) * ((R : ℝ)+1))
    have hdr := hf.weighted_deriv hb hu (projectionWeight_le R) hs
    have hadd : HasDerivAt (fun x => C * ((R:ℝ)+1) * (x-T)) (C*((R:ℝ)+1)) s := by
      simpa only [mul_one] using
        (((hasDerivAt_id' s).sub_const T).const_mul (C * ((R:ℝ)+1)))
    refine ⟨_,hdr.add hadd,?_⟩
    unfold C projectionSpeed
    linarith only [(abs_le.mp hw).1,hl,hm]
  have hc : ContinuousOn (correctedMass C T R f) (Icc 0 S) :=
    (hf.weighted_continuous hb hu (projectionWeight_le R)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    exact fun s hs => (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    obtain ⟨d,hder,hpos⟩ := hd s hs
    exact hder.deriv.symm ▸ hpos

end DSQG
