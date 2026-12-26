/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Total
public import Sqg.Adaptive.Sums

/-!
# Choice of parameters before the orbit and observation cutoff

The terminal mass test may depend on the orbit. The observation threshold
and the size of the auxiliary positive floor depend only on the power.
-/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Ladder
open Cascade.Wide (span span_pos slack slack_pos)

def tiny (β δ : ℝ) : Prop :=
  0 < δ ∧ 3 * δ ≤ min (slack β) (1/33554432) ∧
    128 * span β * (3 * ampl * δ + 8 * toll β * δ^2) ≤ cap β / 4

def threshold (β δ : ℝ) : ℝ :=
  min (δ^2) (min (cap β / 32) (min (1/2) (1 / Real.exp (startCost β))))

variable {β δ : ℝ}

theorem tiny_exists (hb : 0 < β) : ∃ δ, tiny β δ := by
  let w := min (slack β) (1/33554432)
  let L := 128 * span β * (3 * ampl + 8 * toll β)
  have hw : 0 < w := lt_min (slack_pos hb) (by norm_num)
  have hs := span_pos hb
  have ha := ampl_pos
  have ht := toll_pos hb
  have hL : 0 < L := by unfold L; positivity
  have hc := cap_pos β
  let δ := min 1 (min (w / 3) ((cap β / 4) / L))
  have hd : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have h₁ : δ ≤ 1 := min_le_left _ _
  have hh : δ ≤ min (w / 3) ((cap β / 4) / L) := min_le_right _ _
  have h₂ := hh.trans (min_le_left _ _)
  have h₃ := (le_div_iff₀ hL).mp (hh.trans (min_le_right _ _))
  refine ⟨δ,hd,by change 3 * δ ≤ w; linarith only [h₂],?_⟩
  have h4 : δ^2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hd.le h₁
  refine le_trans ?_ h₃
  unfold L
  linarith only [mul_le_mul_of_nonneg_left h4 (mul_nonneg hs.le ht.le)]

theorem threshold_pos (ht : tiny β δ) : 0 < threshold β δ :=
  lt_min (pow_pos ht.1 _) (lt_min (div_pos (cap_pos β) (by norm_num))
    (lt_min (by norm_num) (one_div_pos.mpr (Real.exp_pos _))))

theorem prepare (p : Frame) (ht : tiny p.β δ)
    (ho : observation p < threshold p.β δ) : prepared p (hill p δ) := by
  rcases lt_min_iff.mp ho with ⟨ho₁,ho'⟩
  rcases lt_min_iff.mp ho' with ⟨ho₂,h⟩
  rcases lt_min_iff.mp h with ⟨ho₃,ho₄⟩
  have hr := hill_regular p ht.1
  have hq (i : ℕ) (hi : i ≤ p.J) : p.h i 0 / hill p δ i ≤ observation p := by
    refine le_trans ?_ (hill_init p ht.1)
    exact Finset.single_le_sum
      (f := fun j => p.h j 0 / hill p δ j)
      (fun j hj => div_nonneg (p.h_nn _ _) (hr.1 _ (Finset.mem_Icc.mp hj).2).le)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hi⟩)
  refine ⟨⟨hr,(hill_sqrt p ht.1 ho₁.le).trans ht.2.1⟩,?_,?_,?_⟩
  · intro i hi
    have h := (div_lt_iff₀ (hr.1 _ hi)).mp ((hq _ hi).trans_lt ho₃)
    linarith only [h]
  · have h := (div_lt_iff₀ (hr.1 _ (Nat.zero_le _))).mp
      ((hq _ (Nat.zero_le _)).trans_lt ho₄)
    rwa [one_div,inv_mul_eq_div,lt_div_iff₀' (Real.exp_pos _)] at h
  · have hi := (bill_init p hr).trans
      (mul_le_mul_of_nonneg_left (hill_init p ht.1) (by norm_num))
    have hd := (mul_le_mul_of_nonneg_left (hill_cost p ht.1 ho₁.le)
      (show 0 ≤ 128 * span p.β from mul_nonneg (by norm_num) (span_pos p.hb).le)).trans ht.2.2
    unfold pot due
    linarith only [hi,ho₂,hd]

end DSQG.Adaptive
