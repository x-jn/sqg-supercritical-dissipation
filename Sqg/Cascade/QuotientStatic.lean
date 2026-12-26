/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
public import Mathlib.Analysis.MeanInequalities

/-!
# Spectral inequalities with a floor in the denominator

The mean radius in the tilted distribution is the mean of max(r,N).
The comparison inequality is used only for radii C at least N.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

variable {β N C : ℝ} {a : Field}

private theorem v_pos (hN : 0 < N) (k : Mode) : 0 ≤ v N k :=
  div_nonneg (pow_nonneg (le_min (radius_nonneg k) hN.le) _) (le_max_of_le_right hN.le)

private theorem fact (hN : 0 < N) (k : Mode) : w N k = max (radius k) N * v N k := by
  rw [v, mul_div_cancel₀ _ (hN.trans_le (le_max_right _ _)).ne']

private theorem scalar (hb : 0 < β) (hN : 0 < N) (hcN : N ≤ C)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ (r ^ β - C ^ β) * (max r N - C) := by
  rcases le_total r C with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow hr h hb.le)) (sub_nonpos.mpr (max_le h hcN))
  · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hN.le.trans hcN) h hb.le))
      (sub_nonneg.mpr (le_max_of_le_left h))

theorem dispersion (hb : 0 < β) (hN : 0 < N) (hcN : N ≤ C)
    (hy : Summable (fun k => w N k * ‖a k‖^2))
    (hz : Summable (fun k => v N k * ‖a k‖^2))
    (hd : Summable (fun k => w N k * radius k ^ β * ‖a k‖^2))
    (hg : Summable (fun k => v N k * radius k ^ β * ‖a k‖^2)) :
    C ^ β * (Y N a - C * Z N a) ≤ D β N a - C * G β N a := by
  refine hasSum_le ?_ ((hy.hasSum.sub (hz.hasSum.mul_left C)).mul_left (C ^ β))
    (hd.hasSum.sub (hg.hasSum.mul_left C))
  intro k
  have h := mul_nonneg (scalar hb hN hcN (radius_nonneg k))
    (mul_nonneg (v_pos hN k) (sq_nonneg ‖a k‖))
  rw [fact hN k]
  linarith only [h]

theorem tangent (hb : 0 < β) (hu : β ≤ 1) (hN : 0 < N) (hC : 0 < C)
    (hy : Summable (fun k => w N k * ‖a k‖^2))
    (hz : Summable (fun k => v N k * ‖a k‖^2))
    (hg : Summable (fun k => v N k * radius k ^ β * ‖a k‖^2))
    (h : Y N a ≤ C * Z N a) :
    G β N a ≤ C ^ β * Z N a := by
  calc
    _ ≤ C ^ β * (β / C * Y N a + (1 - β) * Z N a) := by
      refine hasSum_le ?_ hg.hasSum (((hy.hasSum.mul_left (β/C)).add
        (hz.hasSum.mul_left (1-β))).mul_left (C ^ β))
      intro k
      have hr : 0 ≤ max (radius k) N := le_max_of_le_right hN.le
      have ht := Real.geom_mean_le_arith_mean2_weighted hb.le (sub_nonneg.mpr hu)
        (div_nonneg hr hC.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, Real.div_rpow hr hC.le] at ht
      have ht' := (Real.rpow_le_rpow (radius_nonneg k) (le_max_left _ N) hb.le).trans
        ((div_le_iff₀ (Real.rpow_pos_of_pos hC β)).mp ht)
      have h' := mul_le_mul_of_nonneg_right ht' (mul_nonneg (v_pos hN k) (sq_nonneg ‖a k‖))
      rw [fact hN k]
      simp only [div_eq_mul_inv] at h' ⊢
      linarith only [h']
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC.le _)
      refine (add_le_add (mul_le_mul_of_nonneg_left h
        (div_nonneg hb.le hC.le)) (le_refl _)).trans ?_
      rw [← mul_assoc, div_mul_cancel₀ β hC.ne']
      exact le_of_eq (by ring)

end DSQG.Cascade.Quotient
