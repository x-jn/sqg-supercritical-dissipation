/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Net
public import Sqg.DirectedExample.Base

/-! # Exact signed rate on an initial triad -/

@[expose] public section
noncomputable section
namespace DSQG.DirectedExample
open DSQG.Directed

private lemma value_p : radius p = 1 := by norm_num [p,radius]

private lemma value_q : radius q = 2 := by
  have hs : radius q ^ 2 = 4 := by norm_num [radius_sq,q]
  nlinarith only [hs,radius_nonneg q]

private lemma value_r_radical : radius r = Real.sqrt 5 := by norm_num [radius,r,p,q]

private lemma value_r_sq : radius r ^ 2 = 5 := by norm_num [radius_sq,r,p,q]

private lemma strict_r : 2 < radius r := by
  nlinarith only [value_r_sq,radius_nonneg r]

private lemma value_W : W (radius r) = 576 + 256 * radius r := by
  have hc : (1 + radius r)^3 = 16 + 8 * radius r := by
    rw [show (1 + radius r)^3 = 1 + 3 * radius r + (3 + radius r) * radius r^2 by ring,
      value_r_sq]
    ring
  rw [W,show (1 + radius r)^6 = ((1 + radius r)^3)^2 by ring,hc]
  linarith only [value_r_sq]

private lemma value_det : determinant 1 2 (radius r) * 2 = 522 * radius r - 818 := by
  have hp : 0 < radius r := by linarith only [strict_r]
  have hinv : (radius r)⁻¹ = radius r / 5 := by
    rw [← one_div,div_eq_div_iff hp.ne' (by norm_num)]
    linarith only [value_r_sq]
  rw [determinant,value_W,hinv]
  norm_num [W]
  ring

private lemma missing (m d : ℝ) : a m d (third (-p) q) = 0 := by
  norm_num [a,third,modes,r,p,q,Prod.ext_iff]

private lemma vanish (m d : ℝ) (k : Mode) (hk : k ≠ p) : signed (a m d) k q = 0 := by
  by_cases hf : first k q
  · have hz : Directed.phase (a m d) k q = 0 := by
      by_cases hm : k ∈ modes
      · have hlt := hf.2.1
        simp only [modes,Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hk rfl).elim
        · simp [Directed.phase,missing]
        · exact (lt_irrefl _ hlt).elim
        · rw [radius_neg] at hlt
          exact (lt_irrefl _ hlt).elim
        · linarith only [value_q,strict_r,hlt]
        · rw [radius_neg] at hlt
          linarith only [value_q,strict_r,hlt]
      · have hn : k ≠ -p := fun e => hm (by rw [e]; simp [modes])
        have hk0 : a m d k = 0 := by simp [a,hk,hn,hm]
        simp [Directed.phase,hk0]
    simp [signed,split,hf,block,hz]
  · simp [signed,split,hf]

private lemma value_single (m d : ℝ) : signedHigh (a m d) 0 q = signed (a m d) p q := by
  unfold signedHigh
  rw [tsum_eq_single p]
  · simp [value_p]
  · intro k hk
    simp [vanish m d k hk]

/-- Only the velocity mode p contributes. For every nonzero common
amplitude d on the larger modes, the factor d² cancels exactly. -/
theorem row_radical (m d : ℝ) (hd : d ≠ 0) :
    signedHigh (a m d) 0 q =
      ((522 * Real.sqrt 5 - 818) / (1305 + 256 * Real.sqrt 5)) * m := by
  let K := weight 3 q ^ 2 + weight 3 r ^ 2
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (pow_pos (zero_lt_one.trans_le (one_le_weight 3 q)) _) (sq_nonneg _)
  have hnum : determinant 1 2 (radius r) * 2 = 522 * Real.sqrt 5 - 818 := by
    rw [value_det,value_r_radical]
  have hden : K = 1305 + 256 * Real.sqrt 5 := by
    have hw (k : Mode) : weight 3 k ^ 2 = W (radius k) := by rw [weight,W,← pow_mul]
    unfold K
    rw [hw,hw,value_W,value_q,value_r_radical]
    norm_num [W]
    ring
  have ht : third p q = r := rfl
  have hf : first p q := by
    rw [first,ht,value_p,value_q]
    exact ⟨by norm_num,by norm_num,by linarith only [strict_r]⟩
  have hw : wedge p q = 2 := by norm_num [wedge,p,q]
  have hp : a m d p = (m:ℂ) := by simp [a]
  have hq : a m d q = (d:ℂ) := by norm_num [a,modes,q,p,Prod.ext_iff]
  have hr : a m d r = (d:ℂ) := by norm_num [a,modes,r,q,p,Prod.ext_iff]
  have hphase : Directed.phase (a m d) p q = m*d*d := by
    rw [Directed.phase,ht,hp,hq,hr,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  have hE : modeEnergy (a m d) q + modeEnergy (a m d) r = K * d^2 := by
    simp only [K,modeEnergy,hq,hr,Complex.norm_real,Real.norm_eq_abs,sq_abs,add_mul]
  rw [value_single,signed,split,ite_eq_left hf,block,ht,hE,hphase,hw,value_p,value_q,
    ← hnum,← hden,div_mul_eq_mul_div,div_eq_div_iff (mul_ne_zero hK.ne' (pow_ne_zero 2 hd)) hK.ne']
  ring

theorem row_value : ∃ C : ℝ, 0 < C ∧ ∀ m d : ℝ, 0 < d → signedHigh (a m d) 0 q = C*m := by
  refine ⟨(522 * Real.sqrt 5 - 818) / (1305 + 256 * Real.sqrt 5),?_,
    fun m d hd => row_radical m d hd.ne'⟩
  exact div_pos (by linarith only [strict_r,value_r_radical]) (by positivity)

theorem row_at_zero (m : ℝ) : signedHigh (a m 0) 0 q = 0 := by
  have hq : a m 0 q = 0 := by norm_num [a,modes,q,p,Prod.ext_iff]
  simp [value_single,signed,split,block,Directed.phase,hq]

open Filter Topology

/-- The signed quotient can jump as the two larger Fourier amplitudes
go to zero, even along a family with a fixed finite set of modes. -/
theorem row_discontinuous {m : ℝ} (hm : m ≠ 0) :
    ¬ ContinuousAt (fun d : ℝ => signedHigh (a m d) 0 q) 0 := by
  obtain ⟨C,hC,h⟩ := row_value
  intro hc
  have hplus : Tendsto (fun d : ℝ => signedHigh (a m d) 0 q) (𝓝[>] 0) (𝓝 (C*m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (h m d hd).symm
  have he := tendsto_nhds_unique hplus (hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact (mul_ne_zero hC.ne' hm) (he.trans (row_at_zero m))

end DSQG.DirectedExample
