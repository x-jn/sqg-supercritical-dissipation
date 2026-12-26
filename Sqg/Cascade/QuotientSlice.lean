/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientYoung
public import Sqg.Cascade.QuotientTrace
public import Sqg.Cascade.Gradient

/-!
# Freezing the low modes of a terminal trace at one radius

All constants are independent of the cutoff. Neither a critical summability
hypothesis nor a bound at intermediate frequencies is needed.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f : History} {T β ν N B : ℝ}

def slice (N : ℝ) (b : Field) : Field := fun k => if radius k ≤ N then b k else 0

theorem slice_datum (hb : RealMeanZero b) (N : ℝ) : Datum (slice N b) := by
  constructor
  · refine ⟨by simp [slice,hb.1], fun k => ?_⟩
    simp only [slice,radius_neg,hb.2]
    split <;> simp
  · intro m
    obtain ⟨P,hP⟩ := modes_below (N+1)
    refine summable_of_ne_finset_zero (s:=P) ?_
    intro k hk
    have h : ¬radius k ≤ N := fun h => hk (hP _ (h.trans_lt (lt_add_one _)))
    simp [slice,h]

theorem slice_mass (hb : RealMeanZero b) (hs : Summable (fun k => ‖b k‖^2)) (N : ℝ) :
    mass (slice N b) ≤ mass b := by
  refine hasSum_le ?_ (mass_sum (slice_datum hb N).2) (mass_sum_l2 hs)
  intro k
  unfold slice
  split
  · exact le_rfl
  · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg ‖b k‖

theorem slice_tail (hb : RealMeanZero b) (hs : Summable (fun k => ‖b k‖^2)) (hN : 1 ≤ N) :
    ham (b - slice N b) ≤ N⁻¹ * mass b := by
  have hs' := (mass_sub hs (mass_sum (slice_datum hb N).2).summable).1
  refine hasSum_le ?_ (ham_sum_l2 hs') ((mass_sum_l2 hs).mul_left _)
  intro k
  have hn := zero_lt_one.trans_le hN
  by_cases hk : radius k ≤ N
  · simp [slice,hk]
    positivity
  simp only [Pi.sub_apply,slice,ite_eq_right hk,sub_zero]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hn (not_le.mp hk).le) (sq_nonneg _)

private theorem slice_moments (hb : RealMeanZero b) (hs : Summable (fun k => ‖b k‖^2))
    (hN : 1 ≤ N) :
    momentThree (slice N b) = Y N (slice N b) ∧ Y N (slice N b) ≤ N * Z N b := by
  have h := (slice_datum hb N).2
  constructor
  · refine tsum_congr ?_
    intro k
    by_cases hk : radius k ≤ N
    · rw [w,min_eq_left hk]
    · simp [slice,hk]
  · refine hasSum_le ?_ (Y_series h hN).hasSum ((Z_sum_l2 hN hs).mul_left N)
    intro k
    have hn := zero_lt_one.trans_le hN
    by_cases hk : radius k ≤ N
    · simp only [slice,ite_eq_left hk,v,max_eq_right hk,← mul_assoc,mul_div_cancel₀ _ hn.ne',le_refl]
    · simp only [slice,ite_eq_right hk,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_nonneg hn.le (mul_nonneg (v_nonneg hn.le k) (sq_nonneg _))

private theorem first_slice (hb : RealMeanZero b) (hN : 1 ≤ N)
    (hy : Y N (slice N b) ≤ B * normScale β N) :
    firstMom (slice N b) ≤ 64 * Real.sqrt B * N ^ β := by
  have hn := zero_lt_one.trans_le hN
  have he : firstMom (slice N b) = grad N (slice N b) := by
    refine tsum_congr ?_
    intro k
    by_cases hk : radius k ≤ N <;> simp [low,slice,hk]
  rw [he]
  refine (grad_bound (slice_datum hb N).2 hN).trans ?_
  have hnorm : N * normScale β N = (N^β)^2 := by
    rw [normScale,Real.rpow_sub hn,Real.rpow_one,mul_div_cancel₀ _ hn.ne',
      two_mul,Real.rpow_add hn,pow_two]
  have h := mul_le_mul_of_nonneg_left hy hn.le
  rw [mul_left_comm N B,hnorm] at h
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hn.le β), mul_assoc]

def comparisonCost (ν B M P : ℝ) : ℝ :=
  2*(M + P) + 64 * Real.sqrt B + residualCost ν B P

theorem comparisonCost_nn (ν : ℝ) (hB : 0 ≤ B) (a b : Field) :
    0 ≤ comparisonCost ν B (mass a) (mass b) := by
  have hm := mass_nonneg a
  have hp := mass_nonneg b
  have hc := residualCost_nn ν hB hp
  unfold comparisonCost
  positivity

theorem slice_bounds {u : Field} (hβ : 1/2 ≤ β) (hu : β ≤ 1) (ν : ℝ)
    (hb : RealMeanZero b) (hs : Summable (fun k => ‖b k‖^2)) (hB : 0 ≤ B)
    (hN : 1 ≤ N) (hy : N * Z N b ≤ B * normScale β N) (hr : Rapid u)
    (hm : mass u ≤ mass a) :
    let K := comparisonCost ν B (mass a) (mass b)
    let s := slice N b
    firstMom s ≤ K * N^β ∧ ham ((-1:ℝ) • rhs β ν s) ≤ K * N^(2*β-1) ∧ mass (u-s) ≤ K := by
  have hM := mass_nonneg a
  have hP := mass_nonneg b
  have hR := residualCost_nn ν hB hP
  have hg := Real.sqrt_nonneg B
  have hn := zero_lt_one.trans_le hN
  obtain ⟨he,hz⟩ := slice_moments hb hs hN
  have hupper := hz.trans hy
  have hd := slice_datum hb N
  constructor
  · exact (first_slice hb hN hupper).trans (mul_le_mul_of_nonneg_right
      (by unfold comparisonCost; linarith only [hM,hP,hR]) (Real.rpow_nonneg hn.le _))
  constructor
  · let L := N^((2*β-1)/3)
    have hl : 1 ≤ L := Real.one_le_rpow hN (by linarith only [hβ])
    have hL : L^3 = normScale β N := by
      rw [show L = N^((2*β-1)/3) from rfl,← Real.rpow_mul_natCast hn.le]
      norm_num [normScale]
    have h := rhs_one hd (by linarith only [hβ] : 0 < β) hu ν hl (slice_mass hb hs N)
      (B:=B) (by rw [hL,he]; exact hupper) hB
    rw [hL] at h
    have hn' : ham ((-1:ℝ) • rhs β ν (slice N b)) = ham (rhs β ν (slice N b)) := by
      simp [ham,energy]
    rw [hn']
    exact h.trans (mul_le_mul_of_nonneg_right
      (by unfold comparisonCost; linarith only [hM,hP,hg]) (Real.rpow_nonneg hn.le _))
  · refine (mass_sub (mass_sum hr).summable (mass_sum hd.2).summable).2.trans ?_
    unfold comparisonCost
    linarith only [hm,slice_mass hb hs N,hg,hR]

theorem one_Z (a : Field) : Z 1 a = ham a := by
  refine tsum_congr ?_
  intro k
  by_cases hk : k = 0
  · simp [hk, v, w]
  simp only [v,w,min_eq_right (one_le_radius hk),max_eq_left (one_le_radius hk),one_pow,one_div]

theorem slice_limit (hT : 0 < T)
    (hs : ∀ t ∈ Ioo 0 T, Rapid (f t)) (hb : Summable (fun k => ‖b k‖^2))
    (hd : Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0)) (ha : Rapid a) :
    Tendsto (fun t => ham (f t - a)) (𝓝[<] T) (𝓝 (ham (b-a))) := by
  have h' : Tendsto (fun t => ham ((f t - a) - (b-a))) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right] using hd
  simpa only [one_Z] using Z_trace (N:=1) le_rfl hT (f:=fun t => f t-a) (b:=b-a)
    (fun t ht => (mass_sub (mass_sum (hs t ht)).summable (mass_sum ha).summable).1)
    (mass_sub hb (mass_sum ha).summable).1 h'

end DSQG.Cascade.Quotient
