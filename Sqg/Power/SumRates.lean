/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumWindow

/-! # Growth of the shell count and critical Besov seminorms -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set Filter Topology
open Endpoint (scale)

variable {β ν q T : ℝ} {a : Field} {f : History}

private theorem active (hb : 0 < β) (hn : 0 < ν) (i : ℕ) (T : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ n : ℕ, (∀ j ∈ Finset.Ico i (i+n), ν * (scale j)^β * (T-t) ≤ 1) ∧
      Real.log (1/(T-t)) ≤ (n:ℝ) * (2 * Real.log ((2:ℝ)^β)) := by
  let x := ν * (scale i)^β
  have hx : 0 < x := mul_pos hn (Real.rpow_pos_of_pos (Sum.positive i) _)
  have hr := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hb
  have hx' : 0 < (1+x)^2 := by positivity
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T - 1 / (1+x)^2) T :=
    Ioo_mem_nhdsLT (sub_lt_self T (by positivity))
  filter_upwards [ht] with t ht'
  have hpos := sub_pos.mpr ht'.2
  have hbig : (1+x)^2 < 1/(T-t) :=
    (lt_div_iff₀' hpos).mpr ((lt_div_iff₀ hx').mp (by linarith only [ht'.1]))
  have hbig' : 1 ≤ (1/(T-t)) / x :=
    (one_le_div hx).mpr ((show x ≤ (1+x)^2 by nlinarith only [hx,sq_nonneg x]).trans hbig.le)
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hbig' hr
  refine ⟨n+1,?_,?_⟩
  · intro j hj
    have hle := Finset.mem_Ico.mp hj
    have heq : ν * (scale (i+n))^β = x * ((2:ℝ)^β)^n := by
      unfold x scale
      rw [pow_add,Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul
        (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm β (n : ℝ)]
      ring
    rw [← le_div_iff₀ hpos]
    calc
      _ ≤ ν * (scale (i+n))^β := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Sum.positive j).le
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j ≤ i+n)) hb.le) hn.le
      _ ≤ _ := heq.le.trans ((le_div_iff₀' hx).mp hl)
  · have hxlog := Real.log_le_log (show 0 < x^2 by positivity)
      ((show x^2 ≤ (1+x)^2 by nlinarith only [hx]).trans hbig.le)
    rw [Real.log_pow,Nat.cast_ofNat] at hxlog
    have hlog := Real.log_le_log (one_div_pos.mpr hpos) ((div_lt_iff₀' hx).mp hu).le
    rw [Real.log_mul hx.ne' (by positivity),Real.log_pow] at hlog
    linarith only [hxlog,hlog]

theorem besov_rate (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hq : 0 < q) :
    ∀ᶠ t in 𝓝[<] T,
      shellFactor β q (amplitude β ν) / (2 * Real.log ((2:ℝ)^β)) * Real.log (1/(T-t)) ≤
        ∑' j, (block β j (f t))^(q/2) := by
  obtain ⟨i,hi⟩ := lower_besov hb hu hq (amplitude_pos hb hn) (mass a)
  obtain ⟨i',hi'⟩ := eventually_ready hb hn hf.1 a
  let m := max i i'
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  filter_upwards [active hb hn m T, htime] with t h ht
  obtain ⟨n,hclock,hlog⟩ := h
  have ht' := (half_pos hf.1).trans ht.1
  have hs := hf.2.1 t ht' ht.2
  have hv : t ∈ Icc 0 t := right_mem_Icc.mpr ht'.le
  have ha := hs.rapid.atTime hv
  have hl := hi (b := fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    (Rayleigh.mass_sum ha).summable (hs.mass_le hb hu hn hv) (J := 5*(m+n))
    (Finset.Ico m (m+n))
    (fun _ hj => (le_max_left _ _).trans (Finset.mem_Ico.mp hj).1)
    (fun _ hj => Nat.mul_le_mul_left _ (Finset.mem_Ico.mp hj).2.le)
    (fun j hj => pointwise hf hb hu hn j
      (hi' j ((le_max_right _ _).trans (Finset.mem_Ico.mp hj).1))
      (Ioo_subset_Ico_self ht) ((hclock j hj).trans (by linarith only [width_ge hb hu])))
  have hc : shellFactor β q (amplitude β ν) * (n : ℝ) ≤
      ∑ j ∈ Finset.range (5*(m+n)), (block β j (f t))^(q/2) := by
    simpa [shellSum, Nat.card_Ico] using hl
  have hsum := (shell_summable hb hu hq ha).sum_le_tsum (Finset.range (5*(m+n)))
    (fun _ _ => Real.rpow_nonneg (Sum.block_pos _ _ _) _)
  refine le_trans ?_ (hc.trans hsum)
  have hp := Real.log_pos (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hb)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hlog (shellFactor_pos hb hq (amplitude_pos hb hn)).le).trans_eq
    (by ring)

/-- A single estimate for every observation depth J. The shell count
is linear in the lesser of the accessible time depth and J/5, up to
a fixed shift of the observation depth. -/
theorem cover_rate (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ m : ℕ, ∀ᶠ t in 𝓝[<] T, ∃ n : ℕ,
      Real.log (1/(T-t)) ≤ (n:ℝ) * (2 * Real.log ((2:ℝ)^β)) ∧
      ∀ J : ℕ, (min n (J/5 - m) : ℕ) ≤
        coverSum β (amplitude β ν) (fun _ => 1) J (f t) := by
  obtain ⟨_,m,-,-,-,-,-,h⟩ := cover_window hf hb hu hn
  refine ⟨m,?_⟩
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T/2) T := Ioo_mem_nhdsLT (half_lt_self hf.1)
  filter_upwards [active hb hn m T,htime] with t hactive ht
  obtain ⟨n,hclock,hlog⟩ := hactive
  refine ⟨n,hlog,fun J => ?_⟩
  let d := min n (J/5 - m)
  have hd : d ≤ n := min_le_left _ _
  have hd' : d ≤ J/5 - m := min_le_right _ _
  have hs (j : ℕ) (hj : j ∈ Finset.Ico m (m+d)) := Finset.mem_Ico.mp hj
  have hJ : ∀ j ∈ Finset.Ico m (m+d), 5*j ≤ J := by
    intro j hj
    have hmem := hs j hj
    omega
  have hl := (h (b := fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl) (Finset.Ico m (m+d)) (fun j hj => (hs j hj).1) hJ).2 t
    (Ioo_subset_Ico_self ht) (fun j hj => (hclock j (Finset.mem_Ico.mpr
      ⟨(hs j hj).1,(hs j hj).2.trans_le (Nat.add_le_add_left hd m)⟩)).trans
      (by linarith only [width_ge hb hu]))
  simpa only [Finset.sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one] using hl

end DSQG.Power
