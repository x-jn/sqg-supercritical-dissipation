/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientClock
public import Sqg.Rayleigh.Trace

/-!
# Decomposing a mass gap using the velocity of each Fourier coefficient

The low part is tested against the terminal field. Only the first moment
of the low modes at the earlier time is needed in the error bound.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Set Filter Floor Rayleigh
open scoped Topology

variable {a b : Field} {f : History} {β ν M R C t T : ℝ}

def speed (ν : ℝ) (a : Field) := mass a + ν * (1 + mass a)

theorem speed_pos (hn : 0 < ν) (a : Field) : 0 < speed ν a := by
  unfold speed
  have h := mass_nonneg a
  positivity

private theorem speed_le (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (k : Mode) :
    traceSpeed β ν (mass a) k ≤ speed ν a * radius k := by
  have hr := radius_nonneg k
  have hm := mass_nonneg a
  have hp : radius k ^ β ≤ radius k := by
    by_cases hk : k = 0
    · simp [hk,Real.zero_rpow hb.ne']
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_radius hk) hu).trans_eq (Real.rpow_one _)
  rw [traceSpeed,decayRate,abs_of_nonneg (mul_nonneg hn.le (Real.rpow_nonneg hr _)),speed]
  linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hn.le (add_nonneg zero_le_one hm))]

theorem mode_control (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun s => f s k) (𝓝[<] T) (𝓝 (b k)))
    (ht : t ∈ Ioo 0 T) (k : Mode) :
    ‖f t k - b k‖ ≤ speed ν a * (T-t) * radius k := by
  let C := speed ν a * radius k
  have hp : 0 ≤ C := mul_nonneg (speed_pos hn a).le (radius_nonneg k)
  have hLip : LipschitzOnWith ⟨C,hp⟩ (fun s => f s k) (Ioo 0 T) := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f':=fun u => rhs β ν (f u) k) ?_ ?_
    · intro u h
      obtain ⟨S,hS,hST⟩ := exists_between h.2
      have hd := (hf.2.1 S (h.1.trans hS) hST).mode_deriv u ⟨h.1.le,hS.le⟩ k
      exact (hd.hasDerivAt (Icc_mem_nhds h.1 hS)).hasDerivWithinAt
    · intro u h
      have hu' := right_mem_Icc.mpr h.1.le
      have hs := hf.2.1 u h.1 h.2
      change ‖rhs β ν (f u) k‖ ≤ C
      exact (rhs_le_speed (hs.rapid.atTime hu') (hs.mass_le hb hu hn hu') β ν k).trans
        (speed_le hb hu hn k)
  have hdist : dist (f t k) (b k) ≤ C * dist t T := by
    refine le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x:=f t k)).dist (htrace k))
      (((tendsto_const_nhds (x:=t)).dist (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul C) ?_
    filter_upwards [Ioo_mem_nhdsLT hf.1] with u hu' using hLip.dist_le_mul t ht u hu'
  rw [dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2),neg_sub] at hdist
  exact hdist.trans_eq (by unfold C; ring)

private theorem grad_sum (ha : Rapid a) (M : ℝ) :
    HasSum (fun k => low M k * ‖a k‖) (grad M a) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_ ha.summable_radius)
  · intro k
    unfold low
    split
    · exact mul_nonneg (radius_nonneg _) (norm_nonneg _)
    · simp
  · intro k
    unfold low
    split
    · exact le_rfl
    · simpa using mul_nonneg (radius_nonneg k) (norm_nonneg (a k))

theorem split_gap (ha : Rapid a) (hb : Summable (fun k => ‖b k‖^2))
    (hβ : 0 < β) (hu : β ≤ 1) (hM : 1 ≤ M) (hR : 0 < R) (hC : 0 ≤ C)
    (hd : ∀ k, ‖a k - b k‖ ≤ C * radius k) :
    mass a ≤ mass b + 2*C*grad M a + R / high β M * Power.U β M a + (R^β)⁻¹ * massLoss β a := by
  refine hasSum_le ?_ (mass_sum ha)
    ((((mass_sum_l2 hb).add ((grad_sum ha M).mul_left (2*C))).add
      (((Power.Z_series ha hβ hu hM).hasSum.mul_left M).mul_left (R / high β M))).add
        ((massLoss_sum ha hβ hu).mul_left ((R^β)⁻¹)))
  intro k
  have hM' := zero_lt_one.trans_le hM
  have hr := radius_nonneg k
  have hv := Power.v_nonneg β hM'.le k
  have hhigh := high_pos β hM'
  have hpow := Real.rpow_nonneg hr β
  have hbase : 0 ≤ ‖b k‖^2 + 2*C*(low M k * ‖a k‖) := by
    unfold low
    split <;> positivity
  by_cases h : radius k ≤ M
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [low,ite_eq_left h]
    have hxy := (norm_sub_norm_le (a k) (b k)).trans (hd k)
    linarith only [mul_le_mul_of_nonneg_left hxy (norm_nonneg (a k)),
      sq_nonneg (‖a k‖ - ‖b k‖)]
  have hp := hM'.trans (not_le.mp h)
  rcases le_total (radius k) R with hk|hk
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left hbase)
    rw [Power.v,Power.w,min_eq_right (not_le.mp h).le,max_eq_left (not_le.mp h).le]
    calc
      _ ≤ R * (radius k)⁻¹ * ‖a k‖^2 := le_mul_of_one_le_left (sq_nonneg _)
        (by rw [mul_comm]; exact (one_le_inv_mul₀ hp).mpr hk)
      _ = _ := by unfold high; field_simp
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hbase (by positivity)))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv_mul₀
      (Real.rpow_pos_of_pos hR β)).mpr (Real.rpow_le_rpow hR.le hk hβ.le))

end DSQG.Cascade.Defect
