/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Comparison on a Euclidean half-space

The harmonicity used here is Mathlib's Euclidean Laplace equation. The
maximum principle follows by a strictly subharmonic quadratic perturbation
on a closed half-ball. The interior argument uses second derivatives along
an orthonormal basis.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology InnerProductSpace Laplacian Bornology Metric
open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Upper (n : ℕ) := Space (n+1)

private theorem second_nonpos {f g : ℝ → ℝ} {d : ℝ} (hm : IsLocalMax f 0)
    (hg : ∀ᶠ s in 𝓝 0, HasDerivAt f (g s) s) (hd : HasDerivAt g d 0) :
    d ≤ 0 := by
  by_contra! hp
  have hz := hm.hasDerivAt_eq_zero hg.self_of_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s := by
    filter_upwards [self_mem_nhdsWithin,
      hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)] with s hs h
    have hs' : 0 < s := hs
    change 0 < s⁻¹ • (g (0+s) - g 0) at h
    simpa only [zero_add,hz,sub_zero,smul_eq_mul,mul_pos_iff_of_pos_left (inv_pos.mpr hs')] using h
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt f (g s) s ∧ f s ≤ f 0 ∧ 0 < g s :=
    (hg.filter_mono nhdsWithin_le_nhds).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hm).and hpos)
  obtain ⟨t,ht,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have hc : ContinuousOn f (Icc 0 t) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact hg.self_of_nhds.continuousAt.continuousWithinAt
    · exact (h ⟨hs',hs.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope f g ht hc
    (fun _ hx => (h ⟨hx.1,hx.2.le⟩).1)
  have hgt := (h ⟨hs.1,hs.2.le⟩).2.2
  rw [heq,sub_zero] at hgt
  exact hgt.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (h ⟨ht,le_rfl⟩).2.1) ht.le)

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {z : E}

theorem line_deriv (z e : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • e) e t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add z

theorem line_tendsto (z e : E) : Tendsto (fun t : ℝ => z + t • e) (𝓝 0) (𝓝 z) := by
  simpa only [zero_smul,add_zero] using (line_deriv z e 0).continuousAt.tendsto

theorem first_line (h : ContDiffAt ℝ 2 f z) (e : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (z+s • e))
      (fderiv ℝ f (z+t • e) e) t := by
  filter_upwards [(line_tendsto z e).eventually (h.eventually (by simp))] with t ht
  exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line_deriv z e t)

set_option maxHeartbeats 800000 in
theorem second_line (h : ContDiffAt ℝ 2 f z) (e : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (z+t • e) e)
      (iteratedFDeriv ℝ 2 f z ![e,e]) 0 := by
  have hg : DifferentiableAt ℝ (fderiv ℝ f) (z+(0 : ℝ) • e) := by
    rw [zero_smul,add_zero]
    exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh := (hg.hasFDerivAt.comp_hasDerivAt 0 (line_deriv z e 0)).clm_apply
    (hasDerivAt_const (𝕜 := ℝ) (0 : ℝ) e)
  simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Function.comp_apply,zero_smul,add_zero,map_zero] using hh

theorem hessian_of_line (h : ContDiffAt ℝ 2 f z) (e : E) {g : ℝ → ℝ} {d : ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (z+s • e)) (g t) t)
    (hd : HasDerivAt g d 0) : iteratedFDeriv ℝ 2 f z ![e,e] = d := by
  have he : (fun t : ℝ => fderiv ℝ f (z+t • e) e) =ᶠ[𝓝 0] g :=
    (first_line h e).mp (hg.mono (fun _ h₁ h₂ => h₂.unique h₁))
  exact (second_line h e).unique (hd.congr_of_eventuallyEq he)

private theorem neg_hessian (h : ContDiffAt ℝ 2 f z) {ε : ℝ} (hε : 0 < ε)
    (hm : IsLocalMax (fun x : E => f x + ε * ‖x‖^2) z)
    {e : E} (he : ‖e‖ = 1) : iteratedFDeriv ℝ 2 f z ![e,e] < 0 := by
  let p : ℝ → ℝ := fun t => ‖z‖^2 + 2 * (t * ⟪z,e⟫) + t^2
  have hp (t : ℝ) : p t = ‖z+t • e‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
  have hd (t : ℝ) : HasDerivAt p (2 * ⟪z,e⟫ + 2*t) t := by
    have ht := hasDerivAt_id' t
    simpa [p,Pi.pow_def,Pi.add_def] using!
      (((ht.mul_const ⟪z,e⟫).const_mul 2).const_add (‖z‖^2)).add (ht.pow 2)
  have hdd : HasDerivAt (fun t : ℝ => 2 * ⟪z,e⟫ + 2*t) 2 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * ⟪z,e⟫)
  have hm' : IsLocalMax (fun t : ℝ => f (z+t • e) + ε * p t) 0 := by
    filter_upwards [(line_tendsto z e).eventually hm] with t ht
    simpa only [hp,zero_smul,add_zero] using ht
  have hh := second_nonpos hm' ((first_line h e).mono
    (fun t ht => ht.add ((hd t).const_mul ε))) ((second_line h e).add (hdd.const_mul ε))
  linarith only [hh,hε]

end Line


variable {n : ℕ}

def upper (n : ℕ) : Set (Upper n) := {z | 0 ≤ z 0}
def interiorHalf (n : ℕ) : Set (Upper n) := {z | 0 < z 0}

theorem height_continuous : Continuous (fun z : Upper n => z 0) :=
  PiLp.continuous_apply _ _ _

theorem upper_closed : IsClosed (upper n) :=
  isClosed_le continuous_const height_continuous

theorem interiorHalf_open : IsOpen (interiorHalf n) :=
  isOpen_lt continuous_const height_continuous

def Decays (u : Upper n → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ z ∈ upper n, R ≤ ‖z‖ → |u z| < δ

/-- A decaying classical harmonic function on the open half-space with
continuous boundary values. No sign or comparison property is included. -/
structure Poisson (u : Upper n → ℝ) : Prop where
  continuous : ContinuousOn u (upper n)
  harmonic : HarmonicOnNhd u (interiorHalf n)
  decay : Decays u

variable {u v : Upper n → ℝ}

theorem Poisson.neg (h : Poisson u) : Poisson (-u) where
  continuous := h.continuous.neg
  harmonic := h.harmonic.neg
  decay δ hδ := by
    obtain ⟨R,hR,he⟩ := h.decay δ hδ
    exact ⟨R,hR,fun z hz h => by simpa only [Pi.neg_apply,abs_neg] using he z hz h⟩

theorem Poisson.sub (h : Poisson u) (g : Poisson v) : Poisson (u-v) where
  continuous := h.continuous.sub g.continuous
  harmonic := h.harmonic.sub g.harmonic
  decay δ hδ := by
    obtain ⟨R,hR,hb⟩ := h.decay (δ/2) (by positivity)
    obtain ⟨S,_,hc⟩ := g.decay (δ/2) (by positivity)
    refine ⟨max R S,lt_of_lt_of_le hR (le_max_left _ _),fun z hz ht => ?_⟩
    have hh := max_le_iff.mp ht
    exact (abs_sub (u z) (v z)).trans_lt
      ((add_lt_add (hb z hz hh.1) (hc z hz hh.2)).trans_eq (add_halves δ))

theorem Poisson.smul (h : Poisson u) (a : ℝ) : Poisson (a • u) where
  continuous := continuousOn_const.smul h.continuous
  harmonic := h.harmonic.const_smul
  decay δ hδ := by
    have hp : 0 < |a|+1 := by positivity
    obtain ⟨R,hR,hb⟩ := h.decay (δ/(|a|+1)) (by positivity)
    refine ⟨R,hR,fun z hz ht => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    have he := (lt_div_iff₀' hp).mp (hb z hz ht)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)).trans_lt he

private theorem no_strict {x : Upper n} (h : HarmonicAt u x) {ε : ℝ} (hp : 0 < ε)
    (hm : IsLocalMax (fun z => u z + ε * ‖z‖^2) x) : False := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have he : Δ u x = 0 := h.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b] at he
  have hl : (∑ i, iteratedFDeriv ℝ 2 u x ![b i,b i]) < 0 := by
    simpa only [Finset.sum_const_zero] using
      (Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
        (f := fun i => iteratedFDeriv ℝ 2 u x ![b i,b i]) (g := fun _ => (0 : ℝ))
        Finset.univ_nonempty (fun i _ => neg_hessian h.1 hp hm (b.norm_eq_one i)))
  exact hl.ne he

/-- A local maximum principle on compact sets, with no boundary
smoothness condition. -/
theorem compact_bound {K : Set (Upper n)} {M : ℝ}
    (hK : IsCompact K) (hu : ContinuousOn u K)
    (hp : ∀ z ∈ K, M < u z → K ∈ 𝓝 z ∧ HarmonicAt u z) (y : Upper n) (hy : y ∈ K) :
    u y ≤ M := by
  by_contra! hgt
  obtain ⟨x,_,hm⟩ := hK.exists_isMaxOn ⟨y,hy⟩ (continuous_norm.pow 2).continuousOn
  let ε := (u y-M) / (1 + ‖x‖^2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
  have hεx : ε * (1 + ‖x‖^2) = u y - M := div_mul_cancel₀ _ (by positivity)
  have hc : ContinuousOn (fun z => u z + ε * ‖z‖^2) K :=
    hu.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨z,hz,hh⟩ := hK.exists_isMaxOn ⟨y,hy⟩ hc
  have hle : ‖z‖^2 ≤ ‖x‖^2 := hm hz
  have hle' : u y + ε*‖y‖^2 ≤ u z + ε*‖z‖^2 := hh hy
  have hgt' : M < u z := by
    linarith only [hle',hεx,hε,mul_le_mul_of_nonneg_left hle hε.le,
      show 0 ≤ ε*‖y‖^2 by positivity]
  obtain ⟨hn,hd⟩ := hp z hz hgt'
  exact no_strict hd hε (hh.isLocalMax hn)

/-- A bound on the trace propagates to the entire closed half-space. -/
theorem Poisson.bound (h : Poisson u) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z : Upper n, z 0 = 0 → u z ≤ M) (y : Upper n) (hy : y ∈ upper n) : u y ≤ M := by
  by_contra! hgt
  obtain ⟨R,hR,hbnd⟩ := h.decay ((u y + M)/2) (by linarith)
  have hrad (z : Upper n) (hz : z ∈ upper n) (hh : (u y + M)/2 < u z) : ‖z‖ < R := by
    by_contra! hn
    exact hh.not_ge ((le_abs_self _).trans (hbnd z hz hn).le)
  let K := upper n ∩ closedBall (0 : Upper n) R
  have hc : IsCompact K := (isCompact_closedBall (0 : Upper n) R).inter_left upper_closed
  have hy' : y ∈ K :=
    ⟨hy,by rw [mem_closedBall,dist_zero_right]; exact (hrad y hy (by linarith)).le⟩
  refine (show (u y + M)/2 < u y by linarith).not_ge
    (compact_bound hc (h.continuous.mono inter_subset_left) ?_ y hy')
  intro x hx hxp
  have hxi : x ∈ interiorHalf n := by
    have hx0 : 0 ≤ x 0 := hx.1
    exact hx0.lt_of_ne (fun he => by linarith only [hxp,hgt,hb x he.symm])
  have hi : interiorHalf n ⊆ upper n := fun z hz => (show 0 < z 0 from hz).le
  have hball : x ∈ ball (0 : Upper n) R := by
    rw [mem_ball,dist_zero_right]
    exact hrad x hx.1 hxp
  exact ⟨inter_mem (mem_of_superset (interiorHalf_open.mem_nhds hxi) hi)
    (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall),h.harmonic x hxi⟩

end DSQG.Profile.Sheet
