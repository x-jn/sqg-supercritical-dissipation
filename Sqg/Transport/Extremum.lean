/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# Extrema on the lifted square torus
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Topology

variable {a : Field}

/-- One compact square suffices to take spatial maxima. -/
def periodSquare : Set Point :=
  Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)

theorem periodSquare_compact : IsCompact periodSquare :=
  isCompact_Icc.prod isCompact_Icc

theorem periodSquare_nonempty : periodSquare.Nonempty :=
  ⟨(0,0), ⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩

theorem Rapid.exists_in_square (ha : Rapid a) (x : Point) :
    ∃ y ∈ periodSquare, scalar a y = scalar a x := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨i, hi, _⟩ := existsUnique_add_zsmul_mem_Ico hp x.1 0
  obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ico hp x.2 0
  refine ⟨_, ?_, ha.periodic x (i,j)⟩
  simp only [zsmul_eq_mul, zero_add, mul_comm (i : ℝ), mul_comm (j : ℝ)] at hi hj
  exact ⟨Ico_subset_Icc_self hi, Ico_subset_Icc_self hj⟩

theorem Rapid.exists_scalar_max (ha : Rapid a) :
    ∃ y : Point, ∀ z, scalar a z ≤ scalar a y := by
  obtain ⟨y, _, hy⟩ := periodSquare_compact.exists_isMaxOn
    periodSquare_nonempty ha.differentiable_scalar.continuous.continuousOn
  refine ⟨y, fun z => ?_⟩
  obtain ⟨w, hw, hwz⟩ := ha.exists_in_square z
  exact hwz ▸ hy hw

private theorem second_nonpos_at_max {f g : ℝ → ℝ} {v : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g v 0)
    (hm : ∀ t, f t ≤ f 0) : v ≤ 0 := by
  have hmax : IsLocalMax f 0 := Eventually.of_forall hm
  have hg0 : g 0 = 0 := hmax.hasDerivAt_eq_zero (hd 0)
  by_contra! hv
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    have hq := (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (lt_mem_nhds hv)
    filter_upwards [hq, self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).mp ht
  obtain ⟨d, hd₀, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope f g hd₀
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hc' : 0 < g c := hi hc
  rw [hcv] at hc'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm d)) (sub_nonneg.mpr (le_of_lt hd₀)))) hc'

private theorem Rapid.line_deriv (ha : Rapid a) (x v : Point) (z : ℝ) :
    HasDerivAt (fun r : ℝ => scalar a (x + r • v))
      (scalar (DSQG.dx a) (x + z • v) * v.1 + scalar (DSQG.dy a) (x + z • v) * v.2) z := by
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v z := by
    simpa using ((hasDerivAt_id z).smul_const v).const_add x
  rw [← ha.fderiv_scalar]
  exact (ha.differentiable_scalar _).hasFDerivAt.comp_hasDerivAt z hl

/-- The ordinary periodic Laplacian at a spatial maximum has nonpositive sign. -/
theorem Rapid.laplacian_at_max (ha : Rapid a) {x : Point}
    (hm : ∀ y, scalar a y ≤ scalar a x) :
    scalar (DSQG.dx (DSQG.dx a)) x + scalar (DSQG.dy (DSQG.dy a)) x ≤ 0 := by
  refine add_nonpos ?_ ?_
  · let v : Point := (1,0)
    refine second_nonpos_at_max (f := fun r : ℝ => scalar a (x + r • v))
      (g := fun r : ℝ => scalar (DSQG.dx a) (x + r • v)) ?_ ?_ ?_
    · intro t
      simpa only [v, mul_one, mul_zero, add_zero] using ha.line_deriv x v t
    · simpa [v] using ha.dx.line_deriv x v 0
    · intro r
      simpa only [zero_smul, add_zero] using hm (x + r • v)
  · let v : Point := (0,1)
    refine second_nonpos_at_max (f := fun r : ℝ => scalar a (x + r • v))
      (g := fun r : ℝ => scalar (DSQG.dy a) (x + r • v)) ?_ ?_ ?_
    · intro t
      simpa only [v, mul_one, mul_zero, zero_add] using ha.line_deriv x v t
    · simpa [v] using ha.dy.line_deriv x v 0
    · intro r
      simpa only [zero_smul, add_zero] using hm (x + r • v)

end DSQG
