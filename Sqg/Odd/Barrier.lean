/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Resolvent
public import Sqg.Odd.Sine
public import Sqg.Odd.Evolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Physical scalar estimates at a nodal line for unforced dissipative SQG -/

@[expose] public section
noncomputable section
namespace DSQG.North

open Set Filter Topology

private theorem tangent {a : Field} (ha : Rapid a) {x : Point} {σ c : ℝ}
    (h : IsLocalMax (fun z : Point => σ * scalar a z - c * Real.sin z.2) x)
    (v : Point) :
    σ * fderiv ℝ (scalar a) x v = c * (Real.cos x.2 * v.2) := by
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun r : ℝ => scalar a (x + r • v)) (fderiv ℝ (scalar a) x v) 0 := by
    have he := (ha.differentiable_scalar _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
    rw [zero_smul, add_zero] at he
    exact he
  have hs : HasDerivAt (fun r : ℝ => Real.sin (x + r • v).2) (Real.cos x.2 * v.2) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add x.2).sin
  have hm : IsLocalMax
      (fun r : ℝ => σ * scalar a (x + r • v) - c * Real.sin (x + r • v).2) 0 := by
    have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hl.continuousAt.tendsto
    change ∀ᶠ r : ℝ in 𝓝 0, σ * scalar a (x + r • v) - c * Real.sin (x + r • v).2 ≤
      σ * scalar a (x + (0:ℝ) • v) - c * Real.sin (x + (0:ℝ) • v).2
    simpa only [zero_smul, add_zero] using
      (show ∀ᶠ r : ℝ in 𝓝 0, σ * scalar a (x + r • v) - c * Real.sin (x + r • v).2 ≤
        σ * scalar a x - c * Real.sin x.2 from ht.eventually h)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((hd.const_mul σ).sub (hs.const_mul c)))

theorem barrier : Barrier := by
  intro β ν S a f hf hb hu hn ha σ B B' hB hi hw t ht x hx
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  let G := fun r z => σ * scalar (f r) z - B r * Real.sin z.2
  suffices G t x ≤ 0 from sub_nonpos.mp this
  refine comparison ht.1 ?_ ?_ ?_ ?_ x hx
  · have hc : ContinuousOn B (Icc 0 t) := fun r hr =>
      ((hB r (hsub hr)).mono hsub).continuousWithinAt
    have hφ : ContinuousOn (fun z : ℝ × Point => Real.sin z.2.2) (Icc 0 t ×ˢ cell) :=
      (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).continuousOn
    exact (continuousOn_const.mul (hf.scalar_on_square.mono (prod_mono hsub cell_sub))).sub
      ((hc.comp (continuousOn_fst (s := Icc 0 t ×ˢ cell)) (fun _ hy => hy.1)).mul hφ)
  · intro r hr y hy
    obtain ⟨w,hw',he,hs⟩ := copy (hf.rapid.atTime (hsub hr)) y hy
    exact ⟨w,hw',by unfold G; rw [he,hs]⟩
  · intro r hr _ y hy hg hm
    have hr' := hsub hr
    have hp := hf.rapid.atTime hr'
    obtain ⟨b,hb',ho,hval,hd⟩ :=
      sine_difference hp (anti_solves hf hb hu hn ha r hr') σ (B r) β
    have hpos : 0 < scalar b y := (hval y).symm ▸ hg
    have hstrip := inner hb' ho hy hpos
    have hneg := diss_bound hb' ho hb (by linarith) hy hpos.le
      (fun z hz => by rw [hval,hval]; exact hm z hz)
    rw [hd] at hneg
    have htan := tangent hp (loc hstrip hm) (flow (f r) y)
    refine ⟨_, ?_, (((hf.transport hb hu hr' y).mono hsub).const_mul σ).sub
      (((hB r hr').mono hsub).mul_const (Real.sin y.2))⟩
    linarith only [htan, hw r hr' y hstrip, mul_nonneg hn.le hneg]
  · intro y hy
    unfold G
    rw [hf.initial]
    exact sub_nonpos.mpr (hi y hy)

end DSQG.North
