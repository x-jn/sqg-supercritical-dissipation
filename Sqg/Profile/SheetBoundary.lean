/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetPlaneHarmonic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Physical uniqueness for unbounded planar extensions

Prescribe |U| ≤ K |xy| and uniform o(|xy|) as t²+y² → ∞.
For harmonic extensions with a common trace the difference vanishes.
On the strip 0 ≤ t ≤ R, |y| ≤ R the harmonic barrier
δ |xy| + α (x² + R² - t²) dominates the possible linear growth in x.
The proof uses each fixed sign of xy separately.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology Metric InnerProductSpace Laplacian

/-- The growth and gauge at infinity are expressed purely in physical
variables. Affinity in the first spatial variable is not required. -/
structure Physical (U : Upper 2 → ℝ) : Prop where
  continuous : ContinuousOn U (upper 2)
  harmonic : HarmonicOnNhd U (interiorHalf 2)
  bound : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ upper 2, |U z| ≤ K * |z 1 * z 2|
  decay : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ z ∈ upper 2,
    R ≤ z 0 ∨ R ≤ |z 2| → |U z| ≤ δ * |z 1 * z 2|

namespace Barrier

def q (d α R : ℝ) (z : Upper 2) : ℝ :=
  d * (z 1 * z 2) + α * ((z 1)^2 + R^2 - (z 0)^2)

private theorem coord (i : Fin 3) : Continuous (fun z : Upper 2 => z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem smooth (d α R : ℝ) : ContDiff ℝ 2 (q d α R) := by
  have hh (i : Fin 3) : ContDiff ℝ 2 (fun z : Upper 2 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_const.mul ((hh 1).mul (hh 2))).add
    (contDiff_const.mul ((((hh 1).pow 2).add contDiff_const).sub ((hh 0).pow 2)))

private theorem second (d α R : ℝ) (z e : Upper 2) :
    iteratedFDeriv ℝ 2 (q d α R) z ![e,e] = 2 * q d α 0 e := by
  let b := d*(z 1*e 2 + e 1*z 2) + α*(2*z 1*e 1 - 2*z 0*e 0)
  have hh : (fun t : ℝ => q d α R (z+t • e)) =
      fun t : ℝ => q d α R z + b*t + q d α 0 e*t^2 := by
    funext t
    simp only [q,b,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  refine hessian_of_line (smooth d α R).contDiffAt e
    (g := fun t => b + (2*q d α 0 e)*t) ?_ ?_
  · rw [hh]
    refine Eventually.of_forall (fun t => ?_)
    convert (((hasDerivAt_id' t).const_mul b).const_add (q d α R z)).add
      (((hasDerivAt_id' t).pow 2).const_mul (q d α 0 e)) using 1
    norm_num
    ring
  · simpa only [mul_one] using
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2*q d α 0 e)).const_add b

private theorem harmonic (d α R : ℝ) (x : Upper 2) : HarmonicAt (q d α R) x := by
  refine ⟨(smooth d α R).contDiffAt,Eventually.of_forall (fun z => ?_)⟩
  change Δ (q d α R) z = 0
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (q d α R) (EuclideanSpace.basisFun (Fin 3) ℝ),
    Fin.sum_univ_three,second]
  simp [q,EuclideanSpace.basisFun_apply]

def box (d R L : ℝ) : Set (Upper 2) :=
  {z | 0 ≤ z 0 ∧ z 0 ≤ R ∧ |z 1| ≤ L ∧ |z 2| ≤ R ∧ 0 ≤ d * (z 1 * z 2)}

private theorem compact {d R L : ℝ} (hr : 0 < R) (hl : 0 < L) :
    IsCompact (box d R L) := by
  have hc : IsClosed (box d R L) :=
    (isClosed_le continuous_const (coord 0)).inter
      ((isClosed_le (coord 0) continuous_const).inter
        ((isClosed_le (coord 1).abs continuous_const).inter
          ((isClosed_le (coord 2).abs continuous_const).inter
            (isClosed_le continuous_const (continuous_const.mul ((coord 1).mul (coord 2)))))))
  refine (isCompact_closedBall (0 : Upper 2) (2*R+L)).of_isClosed_subset hc ?_
  rintro z ⟨ht,ht',hx,hy,_⟩
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx' hy'
  nlinarith only [pow_le_pow_left₀ ht ht' 2,hx',hy',mul_pos hr hl,sq_nonneg R]

private theorem inside {d R L : ℝ} {z : Upper 2} (ht : 0 < z 0)
    (ht' : z 0 < R) (hx : |z 1| < L) (hy : |z 2| < R) (hs : 0 < d * (z 1 * z 2)) :
    box d R L ∈ 𝓝 z := by
  have hσ : Continuous (fun p : Upper 2 => d*(p 1*p 2)) :=
    continuous_const.mul ((coord 1).mul (coord 2))
  filter_upwards [(coord 0).continuousAt.eventually (lt_mem_nhds ht),
    (coord 0).continuousAt.eventually (gt_mem_nhds ht'),
    (coord 1).abs.continuousAt.eventually (gt_mem_nhds hx),
    (coord 2).abs.continuousAt.eventually (gt_mem_nhds hy),
    hσ.continuousAt.eventually (lt_mem_nhds hs)] with p h₁ h₂ h₃ h₄ h₅
  exact ⟨le_of_lt h₁,le_of_lt h₂,le_of_lt h₃,le_of_lt h₄,le_of_lt h₅⟩

variable {U : Upper 2 → ℝ} {δ d α R : ℝ}

private theorem strip (h : Physical U) (h₀ : ∀ z : Upper 2, z 0 = 0 → U z = 0)
    (hδ : 0 < δ) (hd : |d| = δ) (hr : 0 < R) (ha : 0 < α)
    (hfar : ∀ z ∈ upper 2, R ≤ z 0 ∨ R ≤ |z 2| → |U z| ≤ δ * |z 1 * z 2|)
    {p : Upper 2} (hp : p ∈ upper 2) (ht : p 0 ≤ R) (hy : |p 2| ≤ R)
    (hs : 0 ≤ d * (p 1 * p 2)) : U p ≤ q d α R p := by
  obtain ⟨K,hk,hK⟩ := h.bound
  let L := K*R/α + |p 1| + 1
  have hl : 0 < L := by unfold L; positivity
  have hp' : p ∈ box d R L := ⟨hp,ht,by
    unfold L
    linarith only [show 0 < K*R/α by positivity],hy,hs⟩
  have hc : ContinuousOn (U - q d α R) (box d R L) :=
    (h.continuous.mono (show box d R L ⊆ upper 2 from fun _ hz => hz.1)).sub (smooth _ _ _).continuous.continuousOn
  refine sub_nonpos.mp (compact_bound (compact hr hl) hc ?_ p hp')
  intro z hz hu
  obtain ⟨ht0,htr,hxl,hyr,hσ⟩ := hz
  have hz : z ∈ upper 2 := ht0
  have hv : q d α R z < U z := sub_pos.mp hu
  have htq : (z 0)^2 ≤ R^2 := pow_le_pow_left₀ ht0 htr 2
  have hq : d * (z 1 * z 2) + α * (z 1)^2 ≤ q d α R z :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [htq]) ha.le)
  have hq0 : d * (z 1 * z 2) ≤ q d α R z :=
    (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans hq
  have hu0 : 0 < U z := (hσ.trans hq0).trans_lt hv
  have hs' : 0 < d * (z 1 * z 2) := by
    have hsp : 0 < |z 1 * z 2| := (mul_pos_iff_of_pos_left hk).mp
      ((hu0.trans_le (le_abs_self _)).trans_le (hK z hz))
    rw [← abs_of_nonneg hσ,abs_mul,hd]
    exact mul_pos hδ hsp
  have htf : ¬(R ≤ z 0 ∨ R ≤ |z 2|) := by
    intro hh
    have hh' := hfar z hz hh
    rw [← hd,← abs_mul,abs_of_nonneg hσ] at hh'
    exact hv.not_ge (((le_abs_self _).trans hh').trans hq0)
  have hx' : |z 1| < L := by
    by_contra! hh
    have hk' : K*R < α*|z 1| := (div_lt_iff₀' ha).mp (by
      unfold L at hh
      linarith only [hh,abs_nonneg (p 1)])
    have hxg : |U z| ≤ α*(z 1)^2 := calc
      |U z| ≤ K * |z 1*z 2| := hK z hz
      _ = K * |z 2| * |z 1| := by rw [abs_mul]; ring
      _ ≤ K * R * |z 1| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyr hk.le)
        (abs_nonneg _)
      _ ≤ α * |z 1| * |z 1| := mul_le_mul_of_nonneg_right hk'.le (abs_nonneg _)
      _ = α * (z 1)^2 := by rw [mul_assoc,← sq,sq_abs]
    exact hv.not_ge (((le_abs_self _).trans hxg).trans
      ((le_add_of_nonneg_left hσ).trans hq))
  have ht' : 0 < z 0 := ht0.lt_of_ne (fun he => hu0.ne' (h₀ _ he.symm))
  have hnh := inside ht' (lt_of_not_ge (fun hh => htf (.inl hh))) hx'
    (lt_of_not_ge (fun hh => htf (.inr hh))) hs'
  exact ⟨hnh,(h.harmonic _ ht').sub (harmonic _ _ _ _)⟩

theorem nonpositive (h : Physical U) (h₀ : ∀ z : Upper 2, z 0 = 0 → U z = 0)
    (p : Upper 2) (hp : p ∈ upper 2) : U p ≤ 0 := by
  by_contra! ht
  obtain ⟨K,hk,hK⟩ := h.bound
  have hp' : 0 < |p 1 * p 2| := (mul_pos_iff_of_pos_left hk).mp
    ((ht.trans_le (le_abs_self _)).trans_le (hK p hp))
  let δ := U p / (2*|p 1*p 2|)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * |p 1*p 2| < U p := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [mul_pos ht hp']
  obtain ⟨R,hr,hfar⟩ := h.decay _ hd
  have hnot : ¬(R ≤ p 0 ∨ R ≤ |p 2|) := fun hh =>
    he.not_ge ((le_abs_self _).trans (hfar _ hp hh))
  obtain ⟨d,hd',hs⟩ : ∃ d : ℝ, |d| = δ ∧ 0 ≤ d*(p 1*p 2) := by
    rcases le_total 0 (p 1*p 2) with h' | h'
    · exact ⟨δ,abs_of_pos hd,mul_nonneg hd.le h'⟩
    · exact ⟨-δ,by rw [abs_neg,abs_of_pos hd],mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr hd.le) h'⟩
  rw [← hd',← abs_mul,abs_of_nonneg hs] at he
  let M := (p 1)^2 + R^2 + 1
  have hm : 0 < M := by unfold M; positivity
  let α := (U p - d*(p 1*p 2))/(2*M)
  have ha : 0 < α := div_pos (sub_pos.mpr he) (by positivity)
  have ha' : α*(2*M) = U p - d*(p 1*p 2) := div_mul_cancel₀ _ (by positivity)
  have hv := strip h h₀ hd hd' hr ha hfar hp
    (le_of_not_ge (fun hh => hnot (.inl hh))) (le_of_not_ge (fun hh => hnot (.inr hh))) hs
  have hb : (p 1)^2 + R^2 - (p 0)^2 ≤ M := by unfold M; linarith [sq_nonneg (p 0)]
  unfold q at hv
  linarith only [ha',hv,he,mul_le_mul_of_nonneg_left hb ha.le]

end Barrier

variable {U W : Upper 2 → ℝ} {V : Upper 3 → ℝ}

theorem Physical.sub (h : Physical U) (g : Physical W) : Physical (U-W) where
  continuous := h.continuous.sub g.continuous
  harmonic := h.harmonic.sub g.harmonic
  bound := by
    obtain ⟨A,ha,hA⟩ := h.bound
    obtain ⟨B,hb,hB⟩ := g.bound
    refine ⟨A+B,add_pos ha hb,fun z hz => ?_⟩
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hA _ hz) (hB _ hz))
  decay δ hδ := by
    obtain ⟨A,ha,hA⟩ := h.decay _ (half_pos hδ)
    obtain ⟨B,_,hB⟩ := g.decay _ (half_pos hδ)
    refine ⟨max A B,ha.trans_le (le_max_left _ _),fun z hz ht => ?_⟩
    have ht' := ht.imp (le_trans (le_max_left _ _)) (le_trans (le_max_left _ _))
    have ht'' := ht.imp (le_trans (le_max_right _ _)) (le_trans (le_max_right _ _))
    exact (abs_sub _ _).trans ((add_le_add (hA _ hz ht') (hB _ hz ht'')).trans_eq
      (by rw [← add_mul,add_halves]))

theorem Physical.unique (h : Physical U) (g : Physical W)
    (he : ∀ z : Upper 2, z 0 = 0 → U z = W z) : EqOn U W (upper 2) := by
  intro z hz
  exact le_antisymm
    (sub_nonpos.mp (Barrier.nonpositive (h.sub g) (fun p hp => sub_eq_zero.mpr (he p hp)) z hz))
    (sub_nonpos.mp (Barrier.nonpositive (g.sub h) (fun p hp => sub_eq_zero.mpr (he p hp).symm) z hz))

theorem Poisson.physical (h : Poisson V) (hr : SpatiallyRadial V) :
    Physical (planeExtension V) where
  continuous := Shift.continuous h
  harmonic := Shift.harmonic hr h
  bound := by
    obtain ⟨K,hK⟩ := h.bounded
    refine ⟨|K|+1,by positivity,fun z hz => ?_⟩
    rw [planeExtension,planeAt,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK _ (atHeight_mem hz _)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)
  decay δ hδ := by
    obtain ⟨R,hR,hb⟩ := h.decay δ hδ
    refine ⟨R,hR,fun z hz ht => ?_⟩
    rw [planeExtension,planeAt,abs_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right (hb _ (atHeight_mem hz _) ?_).le (abs_nonneg _)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_atHeight_sq,norm_axis]
    rcases ht with ht | ht
    · exact (pow_le_pow_left₀ hR.le ht 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (pow_le_pow_left₀ hR.le ht 2).trans (le_add_of_nonneg_left (sq_nonneg _))

end DSQG.Profile.Sheet
