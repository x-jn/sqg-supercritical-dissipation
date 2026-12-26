/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Global
public import Sqg.Shear.Example

/-! # Shear estimates for the real periodic equation -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open Set Filter Topology

variable {β ν h A : ℝ} {φ : Point → ℝ}

theorem physical (ha : SmoothDatum φ) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hc : (evenLines (DSQG.coeff φ) ∧ allowed β ν h A 0 (DSQG.coeff φ)) ∨
      (∃ Y, transverse (DSQG.coeff φ) Y ∧
        allowed β ν h A (Y + Real.sqrt (mass (DSQG.coeff φ)) *
          Real.sqrt (excess (DSQG.coeff φ))/ν) (DSQG.coeff φ))) :
    ∃ θ, ClassicalGlobal β ν φ θ ∧ ∀ t, 0 ≤ t →
      Summable (fun k => w h k * ‖DSQG.coeff (θ t) k‖^2) ∧
      Real.exp (ν*t) * H h (DSQG.coeff (θ t)) ≤ H h (DSQG.coeff φ) := by
  have hdata : ∃ Y, allowed β ν h A Y (DSQG.coeff φ) ∧
      ∀ {S : ℝ} {f : History}, Solves β ν (DSQG.coeff φ) f S →
        ∀ t ∈ Icc 0 S, transverse (f t) Y := by
    rcases hc with ⟨hev,hc⟩ | ⟨Y,hy,hc⟩
    · exact ⟨0,hc,fun hf _ hi => parity hf hb hu hn hev hi⟩
    · exact ⟨_,hc,fun hf _ hi =>
        transverse_drift hf hb hu hn hy hi⟩
  obtain ⟨Y,hc',hy⟩ := hdata
  obtain ⟨f,hf⟩ := continuation ha.toDatum hb hu hn hc' hy
  have hθ := hf.toClassical ha.toDatum hb hu
  rw [ha.scalar_coeff] at hθ
  refine ⟨_,hθ,fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [(hθ 1 one_pos).1.initial,mul_zero,Real.exp_zero,one_mul]
    exact ⟨(H_sum ha.toDatum.2 hc'.1 hc'.2.1).summable,le_rfl⟩
  have hs := (hθ t ht).1.toSpectral hb
  exact ⟨(H_sum (hs.datum_at ⟨ht.le,le_rfl⟩).2 hc'.1 hc'.2.1).summable,
    decay hs hb hu hn hc' (hy hs)⟩

theorem waves_physical (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hh : 0 < h) (ht : h ≤ 1/4) :
    let m := ν / (2^30 * h * h^β)
    let d := m * h^2 * Real.sqrt h
    let φ := fun x : Point => 2*m*Real.cos x.1 + 2*d*Real.cos (2*x.2)
    0 < m ∧ 0 < d ∧ SmoothDatum φ ∧ DSQG.coeff φ (1,0) = (m : ℂ) ∧
    DSQG.coeff φ (1,2) = 0 ∧ ∃ θ, ClassicalGlobal β ν φ θ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (m*d/2) * t < ‖DSQG.coeff (θ t) (1,2)‖ := by
  intro m d φ
  obtain ⟨hm,hd,he,hc⟩ := waves_ray (β := β) hn hh ht
  change 0 < m at hm
  change 0 < d at hd
  have ha : Datum (twoWaves m d) := CrossWaves.datum m d le_rfl
  have hφ : φ = scalar (twoWaves m d) := (funext (TwoWaves.scalar_eq m d)).symm
  obtain ⟨f,hf⟩ := parity_stability β ν h (2*m) hb hu hn _ ha he hc
  rw [hφ,ha.coeff_scalar]
  refine ⟨hm,hd,ha.toSmoothDatum,CrossWaves.fundamental _ _,CrossWaves.mixed _ _ le_rfl,
    _,hf.toClassical ha hb hu,?_⟩
  have hlt : m*d/2 < (((2:ℤ):ℝ) - 1) * m * d := by
    norm_num
    linarith only [mul_pos hm hd]
  have hs := CrossWaves.initial_growth le_rfl (hf 1 one_pos).1 hlt
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hi,hs] with t ht' hv
  simpa only [((hf 1 one_pos).1.datum_at (Ioo_subset_Icc_self ht')).coeff_scalar] using hv

end DSQG.Shear
