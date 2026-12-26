/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideEndpoint
public import Sqg.Power.SumKernel

/-!
# Transferring a peak to a single real-power cutoff

The free exponent σ of the observable is independent of the dissipation
power β subject to 0 < σ ≤ β. Taking σ smaller suppresses the contribution
of frequencies far below the observation radius.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

open Set Filter
open Endpoint (scale scale_ge)
open scoped Topology

variable {β ν K M N : ℝ} {a : Field} {σ : Set.Ioc 0 β}

private theorem fraction_mono (hM : 0 < M) (h : M ≤ N) (r : ℝ) :
    M / max r M ≤ N / max r N := by
  have hN := hM.trans_le h
  rcases le_total r N with h'|h'
  · rw [max_eq_right h',div_self hN.ne']
    exact div_le_one_of_le₀ (le_max_right _ _) (hM.le.trans (le_max_right _ _))
  rw [max_eq_left h',max_eq_left (h.trans h')]
  exact div_le_div_of_nonneg_right h (hN.le.trans h')

private theorem power_compare (σ : Set.Ioc 0 β) (hu : β ≤ 1)
    (hM : 0 < M) (h : M ≤ N) (k : Mode) :
    w5 M k ≤ M^(1+σ.val) * Power.w σ.val N k := by
  have hN := hM.trans_le h
  have hs := σ.property.1
  have hs' := σ.property.2.trans hu
  by_cases hk : k = 0
  · subst k
    rw [w5,radius_zero,min_eq_left hM.le,zero_pow (by decide : 5 ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg hM.le _) (Power.Sum.wpos _ hN _)
  have hr := zero_lt_one.trans_le (one_le_radius hk)
  have hp := lt_min hr hM
  calc
    _ = min (radius k) M ^ (1+σ.val) * min (radius k) M ^ (4-σ.val) := by
      rw [← Real.rpow_add hp,show 1+σ.val+(4-σ.val) = 5 by ring, Real.rpow_ofNat]
      rfl
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hp.le (min_le_right _ _) (by positivity : 0 ≤ 1+σ.val))
      (Real.rpow_le_rpow hp.le (min_le_min_left _ h) (by linarith only [hs'] : 0 ≤ 4-σ.val))
      (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hM.le _)

theorem weight_compare (σ : Set.Ioc 0 β) (hu : β ≤ 1)
    (hM : 0 < M) (h : M ≤ N) (k : Mode) :
    M * v5 M k ≤ M^(1+σ.val) * (N * Power.v σ.val N k) := by
  have hN := hM.trans_le h
  have hx := mul_nonneg (Real.rpow_nonneg hM.le (1+σ.val)) (Power.Sum.wpos σ.val hN k)
  calc
    _ = w5 M k * (M / max (radius k) M) := by rw [v5]; ring
    _ ≤ M^(1+σ.val) * Power.w σ.val N k * (N / max (radius k) N) :=
      mul_le_mul (power_compare σ hu hM h k) (fraction_mono hM h _)
        (div_nonneg hM.le (hM.le.trans (le_max_right _ _))) hx
    _ = _ := by rw [Power.v]; ring

theorem Z5_sum_l2 (hM : 1 ≤ M) (ha : Summable (fun k => ‖a k‖^2)) :
    HasSum (fun k => v5 M k * ‖a k‖^2) (Z5 M a) := by
  have hp := zero_le_one.trans hM
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (v5_nonneg hp k) (sq_nonneg _)) ?_ (ha.mul_left (M^5)))
  intro k
  exact mul_le_mul_of_nonneg_right ((div_le_self (w5_nonneg hp k)
    (hM.trans (le_max_right _ _))).trans
      (pow_le_pow_left₀ (le_min (radius_nonneg k) hp) (min_le_right _ _) _)) (sq_nonneg _)

theorem U5_compare (σ : Set.Ioc 0 β) (hu : β ≤ 1)
    (hM : 1 ≤ M) (h : M ≤ N) (ha : Summable (fun k => ‖a k‖^2)) :
    U5 M a ≤ M^(1+σ.val) * Power.U σ.val N a := by
  refine hasSum_le ?_ ((Z5_sum_l2 hM ha).mul_left M)
    (((Power.Sum.zSum (σ.property.2.trans hu) (hM.trans h) ha).mul_left N).mul_left (M^(1+σ.val)))
  intro k
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (weight_compare σ hu (zero_lt_one.trans_le hM) h k) (sq_nonneg ‖a k‖)

theorem bound_lower (σ : Set.Ioc 0 β) (hn : 0 < ν) (hM : 0 < M) (hN : 0 < N) :
    M^(1+σ.val) * ((slack σ.val * ν)^2 * N^(2*β-σ.val)) ≤
      bound σ ν (N^(β-σ.val/2)) M := by
  have hs := slack_pos σ.property.1
  have h1 : M^(1+σ.val) = M * (M^(σ.val/2))^2 := by
    rw [Real.rpow_add hM,Real.rpow_one,pow_two,← Real.rpow_add hM,add_halves]
  have h2 : N^(2*β-σ.val) = (N^(β-σ.val/2))^2 := by
    rw [pow_two,← Real.rpow_add hN,show β-σ.val/2+(β-σ.val/2) = 2*β-σ.val by ring]
  rw [h1,h2]
  have h3 : ν * (N^(β-σ.val/2) * M^(σ.val/2)) ≤ freq σ ν (N^(β-σ.val/2)) M :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hn.le
  unfold bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3 hs.le) 2) hM.le)
  exact le_of_eq (by ring)

theorem eventually_ready (σ : Set.Ioc 0 β) (hn : 0 < ν) {T : ℝ} (hT : 0 < T) (a : Field) :
    ∀ᶠ j : ℕ in atTop, width σ ν ((scale j)^(β-σ.val/2)) 1 ≤ T/2 ∧
      mass a ≤ bound σ ν ((scale j)^(β-σ.val/2)) 1 := by
  have hK : Tendsto (fun j : ℕ => (scale j)^(β-σ.val/2)) atTop atTop :=
    (tendsto_rpow_atTop (offset_pos σ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hA : Tendsto (fun j : ℕ => freq σ ν ((scale j)^(β-σ.val/2)) 1) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (hK.const_mul_atTop hn)
    simp only [freq,Real.one_rpow,mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hn.le
  have hw : Tendsto (fun j : ℕ => width σ ν ((scale j)^(β-σ.val/2)) 1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA
  have hB := hA.const_mul_atTop (slack_pos σ.property.1)
  filter_upwards [hw.eventually (ge_mem_nhds (half_pos hT)),
    hB.eventually (eventually_ge_atTop (mass a + 1))] with j hj hj'
  refine ⟨hj,?_⟩
  change mass a + 1 ≤ slack σ.val * freq σ ν ((scale j)^(β-σ.val/2)) 1 at hj'
  unfold bound
  rw [one_mul]
  linarith only [hj',sq_nonneg (slack σ.val * freq σ ν ((scale j)^(β-σ.val/2)) 1 - 1/2)]

end DSQG.Cascade.Wide
