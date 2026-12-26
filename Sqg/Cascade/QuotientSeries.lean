/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientActive

/-!
# Dissipation on disjoint intervals near the terminal time
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Defect

open Set Filter Floor Rayleigh
open Endpoint (scale scale_ge)
open scoped Topology

variable {a b : Field} {f : History} {β ν T δ A D ρ : ℝ}

private theorem drop (hf : FiniteMaximal β ν a f T) (hβ : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hδ : 0 < δ) (hA : 0 < A) (ht : 0 < T-δ/A)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hd : ∀ t ∈ Ico (T-δ/A) T, D ≤ massLoss β (f t)) :
    2*ν*(1-ρ)*δ * (D/A) ≤ mass (f (T-δ/A)) - mass (f (T-ρ*δ/A)) := by
  let u := T-δ/A
  let v := T-ρ*δ/A
  have hu' : 0 < u := ht
  have hvT : v < T := sub_lt_self _ (by positivity)
  have hρ'' := sub_pos.mpr hρ'
  have htime : v-u = (1-ρ)*δ/A := by unfold u v; ring
  have huv : u < v := sub_pos.mp (htime.symm ▸ (by positivity : 0 < (1-ρ)*δ/A))
  have h := hf.2.1 v (hu'.trans huv) hvT
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun t => mass (f t))
    (fun t => -2 * ν * massLoss β (f t)) huv
    ((h.mass_continuous hβ hu).mono (Icc_subset_Icc_left hu'.le))
    (fun _ ht' => h.mass_deriv hβ hu ⟨hu'.trans ht'.1,ht'.2⟩)
  have hd' := hd s ⟨hs.1.le,hs.2.trans hvT⟩
  have he' := (eq_div_iff (sub_pos.mpr huv).ne').mp he
  rw [htime] at he'
  change 2*ν*(1-ρ)*δ*(D/A) ≤ mass (f u) - mass (f v)
  have hineq := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2*ν*(1-ρ)*δ/A by positivity)
  simp only [div_eq_mul_inv] at he' hineq ⊢
  linarith only [he',hineq]

def cost (β ν M : ℝ) (a b : Field) : ℝ :=
  (high β M / budget β M b)^β / clock β ν M a b

/-- Each summand is controlled by the mass dissipated in an interval
disjoint from the intervals of the other dyadic cutoffs. -/
theorem cost_sum (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdef : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    Summable (fun j : ℕ => cost β ν (scale j) a b) := by
  obtain ⟨δ,hδ,hδ',c,hc,hl⟩ := active_loss hf hb hu hn htrace hdef
  obtain ⟨j₀,hready⟩ := late_dyadic hb hu hn hf.1 a b
  let ρ := ((2:ℝ)^(β/2))⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ < 1 := inv_lt_one_of_one_lt₀
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (half_pos hb))
  have hρ'' := sub_pos.mpr hρ'
  let S := fun j : ℕ => T - δ / clock β ν (scale j) a b
  let W := fun j : ℕ => T - ρ*δ / clock β ν (scale j) a b
  let E := fun j : ℕ => mass (f (S (j+j₀)))
  have hs (j : ℕ) (hj : j₀ ≤ j) : S j ∈ Ioo 0 T := by
    have hA := clock_pos hb hn (scale_ge j) a b
    have hT := hready j hj
    have h := div_le_div_of_nonneg_right
      hδ' hA.le
    unfold S
    exact ⟨by linarith only [h,hT,hf.1],sub_lt_self _ (by positivity)⟩
  have hstep (j : ℕ) : 2*ν*(1-ρ)*δ*c * cost β ν (scale (j+j₀)) a b ≤ E j - E (j+1) := by
    let i := j+j₀
    have hi : j₀ ≤ i := Nat.le_add_left _ _
    have hv := hi.trans (Nat.le_succ i)
    have hA := clock_pos hb hn (scale_ge i) a b
    have hA' := clock_pos hb hn (scale_ge (i+1)) a b
    have hsep : W i ≤ S (i+1) := by
      have h := clock_grows hf hb hu hn htrace i
      have h' : δ / clock β ν (scale (i+1)) a b ≤ ρ*δ / clock β ν (scale i) a b := by
        have he : clock β ν (scale i) a b ≤ ρ * clock β ν (scale (i+1)) a b :=
          (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 2^(β/2))).mpr h
        rw [div_le_div_iff₀ hA' hA]
        linarith only [mul_le_mul_of_nonneg_left he hδ.le]
      unfold W S
      linarith only [h']
    have hst : S i < W i := by
      have h : ρ*δ / clock β ν (scale i) a b < δ / clock β ν (scale i) a b := by
        exact div_lt_div_of_pos_right (mul_lt_of_lt_one_left hδ hρ') hA
      unfold W S
      linarith only [h]
    have hsol := hf.2.1 (S (i+1)) (hs _ hv).1 (hs _ hv).2
    have hanti : mass (f (S (i+1))) ≤ mass (f (W i)) :=
      hsol.mass_antitone hb hu hn
        (show W i ∈ Icc 0 (S (i+1)) from ⟨(hs _ hi).1.le.trans hst.le,hsep⟩)
        (right_mem_Icc.mpr hsol.pos.le) hsep
    have h := drop hf hb hu hn hδ hA (hs _ hi).1 hρ hρ' (hl i (hready i hi))
    change 2*ν*(1-ρ)*δ * ((c*(high β (scale i) / budget β (scale i) b)^β) / clock β ν (scale i) a b) ≤
      mass (f (S i)) - mass (f (W i)) at h
    unfold E
    rw [show j+1+j₀ = i+1 by unfold i; omega]
    change 2*ν*(1-ρ)*δ*c * cost β ν (scale i) a b ≤ mass (f (S i)) - mass (f (S (i+1)))
    unfold cost
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,hanti]
  apply (summable_nat_add_iff j₀).mp
  refine summable_of_sum_range_le (c:=E 0 / (2*ν*(1-ρ)*δ*c)) ?_ ?_
  · intro j
    have hA := clock_pos hb hn (scale_ge (j+j₀)) a b
    have hU := budget_pos β (scale_ge (j+j₀)) b
    have hx := high_pos β (zero_lt_one.trans_le (scale_ge (j+j₀)))
    unfold cost
    positivity
  · intro n
    rw [le_div_iff₀' (by positivity),Finset.mul_sum]
    refine (Finset.sum_le_sum (fun j _ => hstep j)).trans ?_
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (mass_nonneg _)

end DSQG.Cascade.Defect
