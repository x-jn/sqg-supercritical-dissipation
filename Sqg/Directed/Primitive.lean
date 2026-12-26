/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Clock

/-! # Accumulation of the excess rate near the terminal time -/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set

/-- Every primitive of the excess rate grows at least as fast as
−log (T−t) up to a fixed additive constant. Existence of the primitive
is an explicit hypothesis, with no regularity assumption at time T. -/
theorem primitive_lower {E D H L : ℝ → ℝ} {T s B : ℝ}
    (hT : 0 < T) (hs : s < T)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (2 * D t) t)
    (hl : ∀ t ∈ Ioo 0 T, ((576 * (T-t))⁻¹)^2 < E t)
    (hH : ∀ t ∈ Ioo (max 0 s) T, HasDerivAt H (L t) t)
    (hup : ∀ t ∈ Ioo (max 0 s) T, D t ≤ (B + L t) * E t) :
    ∃ C u : ℝ, u ∈ Ioo (max 0 s) T ∧ ∀ t ∈ Ioo u T, C ≤ H t + Real.log (T-t) := by
  let G (t : ℝ) := Real.log (E t) - 2*H t - 2*B*t
  have hsub : Ioo (max 0 s) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (le_max_left _ _)
  have hder (t : ℝ) (ht : t ∈ Ioo (max 0 s) T) :
      ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    have hp : 0 < E t := (sq_nonneg _).trans_lt (hl t (hsub ht))
    have he := (hd t (hsub ht)).log hp.ne'
    have hb : HasDerivAt (fun x => 2*B*x) (2*B) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2*B)
    refine ⟨_,(he.sub ((hH t ht).const_mul 2)).sub hb,?_⟩
    have hq : 2 * D t / E t ≤ 2 * (B + L t) := by
      rw [div_le_iff₀ hp]
      linarith only [hup t ht]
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
  refine ⟨-Real.log 576 - |B| * T - G u / 2,u,⟨hu,hut⟩,?_⟩
  intro t ht
  have hnear : t ∈ Ioo (max 0 s) T := ⟨hu.trans ht.1,ht.2⟩
  have hp := sub_pos.mpr ht.2
  have hg := hmono ⟨hu,hut⟩ hnear ht.1.le
  have hlower := Real.log_lt_log (by positivity) (hl t (hsub hnear))
  rw [Real.log_pow,Real.log_inv,Real.log_mul (by norm_num) hp.ne'] at hlower
  norm_num only [Nat.cast_ofNat] at hlower
  have hbt := mul_le_mul (le_abs_self B) ht.2.le (hsub hnear).1.le (abs_nonneg _)
  dsimp only [G] at hg ⊢
  linarith only [hlower,hbt,hg]

end DSQG.Directed
