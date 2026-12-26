/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideFlux

/-!
# Changing the pair of weights by a common truncated derivative

The quotient comparisons transfer to the lifted field algebraically.
No claim is made that the lifted field solves the evolution equation.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide
open Set Filter Rayleigh
open scoped Topology

variable {N M β ν T : ℝ} {a b : Field} {f : History}

def lift (N : ℝ) (a : Field) : Field := fun k => min (radius k) N • a k

theorem norm_lift (hN : 1 ≤ N) (a : Field) (k : Mode) :
    ‖lift N a k‖ = min (radius k) N * ‖a k‖ := by
  rw [lift,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (le_min (radius_nonneg k) (zero_le_one.trans hN))]

theorem rapid_lift (ha : Rapid a) (hN : 1 ≤ N) : Rapid (lift N a) := by
  intro n
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    ?_ ((ha n).mul_left N)
  intro k
  rw [norm_lift hN,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _)
    (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))

theorem summable_lift (ha : Summable (fun k => ‖a k‖^2)) (hN : 1 ≤ N) :
    Summable (fun k => ‖lift N a k‖^2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (ha.mul_left (N^2))
  intro k
  rw [norm_lift hN,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (le_min (radius_nonneg k) (zero_le_one.trans hN)) (min_le_right _ _) _) (sq_nonneg _)

theorem Y_lift (hN : 1 ≤ N) (a : Field) : Y N (lift N a) = Y5 N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN,w,w5]
  ring

theorem Z_lift (hN : 1 ≤ N) (a : Field) : Z N (lift N a) = Z5 N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN,v,w,v5,w5]
  ring

theorem D_lift (hN : 1 ≤ N) (β : ℝ) (a : Field) : D β N (lift N a) = D5 β N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN,w,w5]
  ring

theorem G_lift (hN : 1 ≤ N) (β : ℝ) (a : Field) : G β N (lift N a) = G5 β N a := by
  refine tsum_congr fun k => ?_
  simp only [norm_lift hN,v,w,v5,w5]
  ring

theorem U_lift (hN : 1 ≤ N) (a : Field) : Floor.U N (lift N a) = U5 N a := by
  rw [Floor.U,U5,Z_lift hN]

theorem U5_nonneg (hN : 1 ≤ N) (a : Field) : 0 ≤ U5 N a :=
  mul_nonneg (zero_le_one.trans hN) (Z5_nonneg hN a)

theorem U5_one (ha : Rapid a) : U5 1 a ≤ mass a := by
  rw [← U_lift (le_refl 1)]
  refine (Floor.U_one (rapid_lift ha (le_refl 1))).trans ?_
  refine hasSum_le ?_ (mass_sum (rapid_lift ha (le_refl 1))) (mass_sum ha)
  intro k
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_lift (le_refl 1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)

theorem U5_limit (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) (hN : 1 ≤ N) :
    Tendsto (fun t => U5 N (f t)) (𝓝[<] T) (𝓝 (U5 N b)) := by
  obtain ⟨b',_,hb',_,ht,hd,_⟩ := hf.nonzero_trace hb hu hn
  have he : b' = b := funext fun k => tendsto_nhds_unique (ht k) (htrace k)
  subst b'
  have hs (t : ℝ) (ht' : t ∈ Ioo 0 T) :=
    (mass_sum ((hf.2.1 t ht'.1 ht'.2).rapid.atTime (right_mem_Icc.mpr ht'.1.le))).summable
  have hc : Tendsto (fun t => ham (lift N (f t) - lift N b)) (𝓝[<] T) (𝓝 0) := by
    have hd' : Tendsto (fun t => N^2 * ham (f t-b)) (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero] using hd.const_mul (N^2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd'
      (Eventually.of_forall fun _ => tsum_nonneg fun k =>
        mul_nonneg (inv_nonneg.mpr (radius_nonneg k)) (sq_nonneg _)) ?_
    filter_upwards [Ioo_mem_nhdsLT hf.1] with t ht'
    have hl : lift N (f t) - lift N b = lift N (f t - b) := by
      ext k
      simp [lift,smul_sub]
    rw [hl]
    have hsum := (mass_sub (hs _ ht') hb').1
    refine hasSum_le ?_ (ham_sum_l2 (summable_lift hsum hN)) ((ham_sum_l2 hsum).mul_left (N^2))
    intro k
    rw [norm_lift hN,mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (le_min (radius_nonneg k) (zero_le_one.trans hN)) (min_le_right _ _) _)
      (mul_nonneg (inv_nonneg.mpr (radius_nonneg _)) (sq_nonneg _))
  simp only [← U_lift hN]
  exact (Z_trace hN hf.1 (f:=fun t => lift N (f t))
    (fun t ht' => summable_lift (hs t ht') hN) (summable_lift hb' hN) hc).const_mul N

theorem grad_band (ha : Rapid a) (hM : 1 ≤ M) :
    grad (2*M) a ≤ grad M a + 1/M * grad (2*M) (lift (2*M) a) := by
  have hp := zero_lt_one.trans_le hM
  have hm : 1 ≤ 2*M := by linarith only [hM]
  refine hasSum_le ?_ (wide_low_series ha (2*M)).hasSum ((wide_low_series ha M).hasSum.add
    ((wide_low_series (rapid_lift ha hm) (2*M)).hasSum.mul_left (1/M)))
  intro k
  rw [norm_lift hm]
  by_cases h : radius k ≤ M
  · have h' : radius k ≤ 2*M := by linarith only [h,hM]
    rw [low,low,ite_eq_left h,ite_eq_left h',min_eq_left h']
    have hr := radius_nonneg k
    exact le_add_of_nonneg_right (by positivity)
  by_cases h' : radius k ≤ 2*M
  · rw [low,low,ite_eq_right h,ite_eq_left h',min_eq_left h',zero_mul,zero_add]
    have hr := hp.trans (not_le.mp h)
    have hx : 1 ≤ 1/M * radius k := by
      rw [one_div]
      exact (one_le_inv_mul₀ hp).mpr (not_le.mp h).le
    exact (le_mul_of_one_le_left (by positivity) hx).trans_eq (by ring)
  simp [low,h,h']

theorem grad_initial (ha : Rapid a) :
    grad 1 a ≤ grad 1 (lift 1 a) := by
  refine hasSum_le ?_ (wide_low_series ha 1).hasSum
    (wide_low_series (rapid_lift ha (le_refl 1)) 1).hasSum
  intro k
  rw [norm_lift (le_refl 1)]
  by_cases h : k = 0
  · simp [h,low]
  rw [min_eq_right (one_le_radius h),one_mul]

end DSQG.Cascade.Wide
