/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Descent

/-!
# A logarithmic bound at every sufficiently high observation cutoff

The scale M of the witness is no larger than N. Its cost grows as a
power of 16 + log₂(N/M). The constant depends only on the PDE exponent.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder
open Set Filter
open scoped Topology
open Endpoint (scale scale_ge)
open Cascade.Wide (Z5 U5 U5_limit span)

def peak (β ν c : ℝ) (J : ℕ) (b : Field) : Prop :=
  ∃ i ≤ J, c * (ν * (scale J)^β)^2 ≤ base i^10 * Z5 (scale (J-i)) b

variable {β ν δ c T : ℝ} {a b : Field} {f : History}

theorem pointwise (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hd : small β δ) :
    ∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T, ν * (scale J)^β * (T-t) ≤ 1 →
      peak β ν (tolerance β δ) J (f t) := by
  filter_upwards [ready hb hn hf.1 hd.1 a] with J hJ
  intro t ht ht'
  have hk := mul_pos hn (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge J)) β)
  let p : Frame := ⟨β,ν,T,t,a,f,J,hf,hb,hu,hn,ht,ht',
    hJ.1.trans_le (mul_le_mul_of_nonneg_left ht.1 hk.le)⟩
  have h := p.not_quiet hd hJ.2
  rw [Frame.quiet] at h
  push Not at h
  obtain ⟨i,hi,hh⟩ := h
  refine ⟨i,hi,?_⟩
  rw [Frame.h,p.path_zero,margin,div_lt_div_iff₀ (pow_pos (base_pos i) _) (pow_pos p.K_pos _),
    mul_comm _ (base i^10)] at hh
  exact hh.le

theorem Z5_limit (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) {M : ℝ} (hm : 1 ≤ M) :
    Tendsto (fun t => Z5 M (f t)) (𝓝[<] T) (𝓝 (Z5 M b)) := by
  have h := (U5_limit hf hb hu hn htrace hm).div_const M
  simpa only [U5,mul_div_cancel_left₀ _ (zero_lt_one.trans_le hm).ne'] using h

theorem terminal (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hd : small β δ)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) :
    ∀ᶠ J : ℕ in atTop, peak β ν (tolerance β δ) J b := by
  filter_upwards [pointwise hf hb hu hn hd] with J hJ
  by_contra h
  rw [peak] at h
  push Not at h
  let K := ν * (scale J)^β
  have hk : 0 < K := mul_pos hn (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge J)) β)
  have he (i : ℕ) (hi : i ≤ J) : ∀ᶠ t in 𝓝[<] T,
      base i^10 * Z5 (scale (J-i)) (f t) < tolerance β δ * K^2 :=
    ((Z5_limit hf hb hu hn htrace (scale_ge (J-i))).const_mul (base i^10)).eventually
      (gt_mem_nhds (h i hi))
  have hall := (eventually_all_finset (Finset.range (J+1))).mpr
    (fun i hi => he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hlate : max (T/2) (T-1/K) < T :=
    max_lt (half_lt_self hf.1) (sub_lt_self _ (one_div_pos.mpr hk))
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (max (T/2) (T-1/K)) T from
    Ioo_mem_nhdsLT hlate).and hall).exists
  have hu' := (le_max_right _ _).trans ht.1.le
  have hc : K * (T-t) ≤ 1 := (le_div_iff₀' hk).mp (sub_le_comm.mp hu')
  obtain ⟨i,hi,hi'⟩ := hJ t ⟨(le_max_left _ _).trans ht.1.le,ht.2⟩ hc
  exact hi'.not_gt (ht' i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

/-- One constant for all positive viscosities, data and lifespans. -/
theorem logarithmic (hb : 0 < β) (hu : β ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν T : ℝ} {a : Field} {f : History}, 0 < ν →
      FiniteMaximal β ν a f T →
        (∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T, ν * (scale J)^β * (T-t) ≤ 1 →
          peak β ν c J (f t)) ∧
        ∀ b : Field, (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) →
          ∀ᶠ J : ℕ in atTop, peak β ν c J b := by
  obtain ⟨δ,hd⟩ := small_exists hb
  refine ⟨tolerance β δ,tolerance_pos hb hd.1,?_⟩
  intro ν T a f hn hf
  exact ⟨pointwise hf hb hu hn hd, fun _ ht => terminal hf hb hu hn hd ht⟩

end DSQG.Ladder
