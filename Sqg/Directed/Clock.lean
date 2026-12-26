/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # An instantaneous rate forced by a finite terminal time -/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set

/-- A lower bound of order (T−t)⁻² forces the logarithmic derivative
to exceed every rate 2B + 2c/(T−t) with c < 1 arbitrarily late.
The argument uses no differentiability at the terminal time. -/
theorem clock_pulse {E D : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (2 * D t) t)
    (hl : ∀ t ∈ Ioo 0 T, ((576 * (T-t))⁻¹)^2 < E t)
    (s c B : ℝ) (hs : s < T) (hc : c < 1) :
    ∃ t ∈ Ioo (max 0 s) T, (B + c / (T-t)) * E t < D t := by
  by_contra! h
  let G (t : ℝ) := Real.log (E t) + 2*c * Real.log (T-t) - 2*B*t
  have hsub : Ioo (max 0 s) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (le_max_left _ _)
  have hder (t : ℝ) (ht : t ∈ Ioo (max 0 s) T) :
      ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    have hp : 0 < E t := (sq_nonneg _).trans_lt (hl t (hsub ht))
    have hgap := sub_pos.mpr ht.2
    have he := (hd t (hsub ht)).log hp.ne'
    have hg := (((hasDerivAt_id' t).const_sub T).log hgap.ne').const_mul (2*c)
    have hb : HasDerivAt (fun x => 2*B*x) (2*B) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2*B)
    refine ⟨_,(he.add hg).sub hb,?_⟩
    have hq : 2 * D t / E t ≤ 2 * (B + c / (T-t)) := by
      rw [div_le_iff₀ hp]
      linarith only [h t ht]
    simp only [div_eq_mul_inv] at hq ⊢
    linarith only [hq]
  have hmono : AntitoneOn G (Ioo (max 0 s) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun t ht => (hder t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hder t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hD,hneg⟩ := hder t (interior_subset ht)
      rw [hD.deriv]
      exact hneg
  obtain ⟨u,hu,hut⟩ := exists_between (max_lt hT hs)
  let C := G u + 2 * Real.log 576 + 2 * |B| * T
  have hden : 0 < 2 * (1-c) := mul_pos zero_lt_two (sub_pos.mpr hc)
  obtain ⟨t,ht,htt⟩ := exists_between
    (max_lt hut (sub_lt_self T (Real.exp_pos (-C / (2*(1-c))))))
  obtain ⟨hut',hne⟩ := max_lt_iff.mp ht
  have hnear : t ∈ Ioo (max 0 s) T := ⟨hu.trans hut',htt⟩
  have hp := sub_pos.mpr htt
  have hg := hmono ⟨hu,hut⟩ hnear hut'.le
  have hlower := Real.log_lt_log (by positivity) (hl t (hsub hnear))
  rw [Real.log_pow,Real.log_inv,Real.log_mul (by norm_num) hp.ne'] at hlower
  norm_num only [Nat.cast_ofNat] at hlower
  have hsmall : Real.log (T-t) * (2*(1-c)) < -C :=
    (lt_div_iff₀ hden).mp ((Real.log_lt_iff_lt_exp hp).mpr (by linarith only [hne]))
  have hbt := mul_le_mul (le_abs_self B) htt.le (hsub hnear).1.le (abs_nonneg _)
  dsimp only [C,G] at hsmall hg
  linarith only [hlower,hsmall,hbt,hg]

end DSQG.Directed
