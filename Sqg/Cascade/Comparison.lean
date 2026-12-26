/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Defs
public import Sqg.Barrier

/-! # Affine barriers for one step of the frequency iteration -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade
open Set

variable {E : ℝ → ℝ} {S u K b v : ℝ}

theorem line_barrier (hu : u < S) (hc : ContinuousOn E (Icc u S))
    (h₀ : E u < b + v*u)
    (hd : ∀ t ∈ Ioo u S, E t = b + v*t →
      ∃ d, HasDerivAt E d t ∧ d < v) :
    E S ≤ b + v*S := by
  have hmap : MapsTo (fun r => r+u) (Icc 0 (S-u)) (Icc u S) :=
    fun _ h => ⟨le_add_of_nonneg_left h.1,le_sub_iff_add_le.mp h.2⟩
  let g := fun r => E (r+u) - v*(r+u)
  have hg : g (S-u) ≤ b := by
    apply barrier (sub_pos.mpr hu) (E := g)
    · exact (hc.comp (continuousOn_id.add continuousOn_const) hmap).sub
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const))
    · simpa [g,sub_lt_iff_lt_add] using h₀
    intro r hr ht
    obtain ⟨d,hd',hdv⟩ := hd (r+u)
      ⟨lt_add_of_pos_left _ hr.1,lt_sub_iff_add_lt.mp hr.2⟩ (sub_eq_iff_eq_add.mp ht)
    have hr' := (hasDerivAt_id' r).add_const u
    refine ⟨d*1-v*1,?_,by linarith only [hdv]⟩
    exact (hd'.comp r hr').sub (hr'.const_mul v)
  simpa [g,sub_le_iff_le_add] using hg

theorem after_wait (hu : u < S) (hc : ContinuousOn E (Icc u S)) (hv : 0 < v)
    (h₀ : E u < K + v*(S-u))
    (hd : ∀ t ∈ Ioo u S, K ≤ E t → ∃ d, HasDerivAt E d t ∧ d < -v) :
    E S ≤ K := by
  have h := line_barrier (v := -v) (b := K+v*S) hu hc
    (by linarith only [h₀]) (fun t ht he => hd t ht (by
      linarith only [he,mul_pos hv (sub_pos.mpr ht.2)]))
  linarith only [h]

theorem short_growth (hS : 0 < S) (hc : ContinuousOn E (Icc 0 S)) (hv : 0 < v)
    (h₀ : E 0 < K - v*S)
    (hd : ∀ t ∈ Ioo 0 S, E t ≤ K → ∃ d, HasDerivAt E d t ∧ d < v) :
    E S ≤ K := by
  have h := line_barrier (v := v) (b := K-v*S) hS hc
    (by simpa only [mul_zero,add_zero] using h₀) (fun t ht he => hd t ht (by
      linarith only [he,mul_pos hv (sub_pos.mpr ht.2)]))
  linarith only [h]

end DSQG.Cascade
