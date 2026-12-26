/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Descent
public import Sqg.Adaptive.WeightDefs

/-! # The lower bound for the whole finite sum, including at the weak trace -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Filter Ladder
open scoped Topology
open Endpoint (scale scale_ge)
open Cascade.Wide (Z5 Z5_nonneg)

variable {β ν T δ : ℝ} {a b : Field} {f : History}

theorem pulse_eq (p : Frame) : pulse p.J (p.f p.t) = observation p * p.K := by
  rw [pulse,observation,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Frame.h,p.path_zero,Real.sqrt_div (Z5_nonneg (p.M_ge i) _),
      Real.sqrt_sq p.K_pos.le,mul_assoc,div_mul_cancel₀ _ p.K_pos.ne']
  rfl

theorem at_time (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hd : tiny β δ) :
    ∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T, ν * (scale J)^β * (T-t) ≤ 1 →
      threshold β δ * (ν * (scale J)^β) ≤ pulse J (f t) := by
  filter_upwards [ready hb hn hf.1 hd.1 a] with J hJ
  intro t ht htime
  have hk := mul_pos hn (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge J)) β)
  let p : Frame := ⟨β,ν,T,t,a,f,J,hf,hb,hu,hn,ht,htime,
    hJ.1.trans_le (mul_le_mul_of_nonneg_left ht.1 hk.le)⟩
  exact (mul_le_mul_of_nonneg_right (lower p hd hJ.2) p.K_pos.le).trans_eq (pulse_eq p).symm

theorem at_trace (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hd : tiny β δ)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) :
    ∀ᶠ J : ℕ in atTop, threshold β δ * (ν * (scale J)^β) ≤ pulse J b := by
  filter_upwards [at_time hf hb hu hn hd] with J hJ
  let K := ν * (scale J)^β
  have hk : 0 < K := mul_pos hn (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_ge J)) β)
  have he : Tendsto (fun t => pulse J (f t)) (𝓝[<] T) (𝓝 (pulse J b)) := by
    unfold pulse
    apply tendsto_finsetSum
    intro i _
    exact ((Z5_limit hf hb hu hn htrace (scale_ge (J-i))).sqrt).const_mul _
  apply ge_of_tendsto he
  have hlate : max (T/2) (T-1/K) < T :=
    max_lt (half_lt_self hf.1) (sub_lt_self _ (one_div_pos.mpr hk))
  filter_upwards [Ioo_mem_nhdsLT hlate] with t ht
  have hu' := (le_max_right _ _).trans ht.1.le
  exact hJ t ⟨(le_max_left _ _).trans ht.1.le,ht.2⟩ ((le_div_iff₀' hk).mp (sub_le_comm.mp hu'))

/-- The same constant works for all viscosities, lifespans and data. -/
theorem necessary (hb : 0 < β) (hu : β ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν T : ℝ} {a : Field} {f : History}, 0 < ν →
      FiniteMaximal β ν a f T →
        (∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T, ν * (scale J)^β * (T-t) ≤ 1 →
          c * (ν * (scale J)^β) ≤ pulse J (f t)) ∧
        ∀ b : Field, (∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) →
          ∀ᶠ J : ℕ in atTop, c * (ν * (scale J)^β) ≤ pulse J b := by
  obtain ⟨δ,hd⟩ := tiny_exists hb
  refine ⟨threshold β δ,threshold_pos hd,?_⟩
  intro ν T a f hn hf
  exact ⟨at_time hf hb hu hn hd,fun _ ht => at_trace hf hb hu hn hd ht⟩

end DSQG.Adaptive
