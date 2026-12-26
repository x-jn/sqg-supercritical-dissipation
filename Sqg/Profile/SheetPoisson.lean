/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetMaximum

/-!
# Normalized stream and scalar extensions

Write V for the decaying harmonic extension of the scalar F. The stream
potential is the boundary trace of H, with vertical derivative -V. The
two extensions are uniquely determined by F on the closed half-space.
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet

open Set Filter Topology InnerProductSpace Laplacian Metric
variable {n : ℕ}

def atHeight (t : ℝ) (y : Space n) : Upper n :=
  WithLp.toLp 2 (Fin.cons t (fun i => y i))

def ground (z : Upper n) : Space n := WithLp.toLp 2 (fun i => z i.succ)

def boundary (u : Upper n → ℝ) (y : Space n) : ℝ := u (atHeight 0 y)

@[simp] theorem height_atHeight (t : ℝ) (y : Space n) : atHeight t y 0 = t := by
  simp [atHeight]

@[simp] theorem succ_atHeight (t : ℝ) (y : Space n) (i : Fin n) :
    atHeight t y i.succ = y i := by simp [atHeight]

@[simp] theorem atHeight_ground (z : Upper n) : atHeight (z 0) (ground z) = z := by
  ext i
  cases i using Fin.cases <;> simp [ground]

theorem atHeight_mem {t : ℝ} (ht : 0 ≤ t) (y : Space n) : atHeight t y ∈ upper n := by
  show 0 ≤ atHeight t y 0
  rwa [height_atHeight]

theorem atHeight_continuous_left (y : Space n) : Continuous (fun t => atHeight t y) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact continuous_id
  · simp only [Fin.cons_succ]
    exact continuous_const

theorem atHeight_continuous_right (t : ℝ) : Continuous (atHeight (n := n) t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact continuous_const
  · simp only [Fin.cons_succ]
    exact PiLp.continuous_apply _ _ _

theorem norm_atHeight_sq (t : ℝ) (y : Space n) :
    ‖atHeight t y‖^2 = t^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq y]
  simp only [height_atHeight,succ_atHeight,Real.norm_eq_abs,sq_abs]

@[simp] theorem norm_atHeight_zero (y : Space n) : ‖atHeight 0 y‖ = ‖y‖ := by
  have h : ‖atHeight 0 y‖^2 = ‖y‖^2 := by simp [norm_atHeight_sq]
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _))
    (le_of_sq_le_sq h.ge (norm_nonneg _))

variable {u v H V : Upper n → ℝ}

theorem Poisson.boundary_continuous (h : Poisson u) : Continuous (boundary u) :=
  continuousOn_univ.mp (h.continuous.comp (atHeight_continuous_right 0).continuousOn
    (fun y _ => atHeight_mem le_rfl y))

theorem Poisson.vertical_continuous (h : Poisson u) (y : Space n) :
    ContinuousOn (fun t => u (atHeight t y)) (Ici 0) :=
  h.continuous.comp (atHeight_continuous_left y).continuousOn (fun _ ht => atHeight_mem ht y)

theorem Poisson.vertical_limit (h : Poisson u) (y : Space n) :
    Tendsto (fun t => u (atHeight t y)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨R,hR,hh⟩ := h.decay δ hδ
  filter_upwards [eventually_ge_atTop R] with t ht
  rw [dist_zero_right,Real.norm_eq_abs]
  have h1 := PiLp.norm_apply_le (atHeight t y) 0
  rw [height_atHeight,Real.norm_eq_abs] at h1
  exact hh _ (atHeight_mem (hR.le.trans ht) y) (ht.trans ((le_abs_self _).trans h1))

theorem Poisson.bounded (h : Poisson u) : ∃ B : ℝ, ∀ z ∈ upper n, |u z| ≤ B := by
  obtain ⟨R,hR,he⟩ := h.decay 1 one_pos
  have hc := (isCompact_closedBall (0 : Upper n) R).inter_left upper_closed
  have hz : (0 : Upper n) ∈ upper n ∩ closedBall 0 R :=
    ⟨by simp [upper],mem_closedBall_self hR.le⟩
  obtain ⟨x,_,hm⟩ := hc.exists_isMaxOn ⟨0,hz⟩ (h.continuous.abs.mono inter_subset_left)
  refine ⟨max 1 |u x|,fun z h0 => ?_⟩
  rcases le_total R ‖z‖ with ht | ht
  · exact (he z h0 ht).le.trans (le_max_left _ _)
  · exact (hm ⟨h0,by rwa [mem_closedBall,dist_zero_right]⟩).trans (le_max_right _ _)

theorem Poisson.le_of_trace_le (h : Poisson u) (g : Poisson v) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ y, boundary u y ≤ boundary v y + a) {z : Upper n} (hz : z ∈ upper n) :
    u z ≤ v z + a := by
  rw [add_comm,← sub_le_iff_le_add]
  apply (h.sub g).bound ha _ z hz
  intro x hx
  have ht := hb (ground x)
  unfold boundary at ht
  have he : atHeight 0 (ground x) = x := by rw [← hx,atHeight_ground]
  rw [he] at ht
  exact sub_le_iff_le_add'.mpr ht

theorem Poisson.unique (h : Poisson u) (g : Poisson v) (he : boundary u = boundary v) :
    EqOn u v (upper n) := by
  intro z hz
  have h1 := h.le_of_trace_le g le_rfl (fun y => by simp [he]) hz
  have h2 := g.le_of_trace_le h le_rfl (fun y => by simp [he]) hz
  exact le_antisymm (by simpa using h1) (by simpa using h2)

theorem Poisson.nonnegative (h : Poisson u) (hf : ∀ y, 0 ≤ boundary u y)
    {z : Upper n} (hz : z ∈ upper n) : 0 ≤ u z := by
  have hn : (-u) z ≤ 0 := by
    refine h.neg.bound le_rfl (fun x hx => ?_) z hz
    have ht := hf (ground x)
    unfold boundary at ht
    have he : atHeight 0 (ground x) = x := by rw [← hx,atHeight_ground]
    rw [he] at ht
    exact neg_nonpos.mpr ht
  exact neg_nonpos.mp hn

/-- Realization of the multiplier pair (Λ⁻¹F,F) by classical decaying
harmonic extensions. A one-sided derivative of V at height zero suffices
for absolute convergence of the fractional integral. -/
structure Extension (H V : Upper n → ℝ) : Prop where
  stream : Poisson H
  scalar : Poisson V
  normal : ∀ (y : Space n) (t : ℝ), 0 < t →
    HasDerivAt (fun s => H (atHeight s y)) (-V (atHeight t y)) t
  traceDeriv : ∀ y : Space n, DifferentiableWithinAt ℝ (fun s => V (atHeight s y)) (Ici 0) 0

theorem Extension.monotone_vertical (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (y : Space n) : AntitoneOn (fun t => H (atHeight t y)) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (h.stream.vertical_continuous y)
  · rw [interior_Ici]
    exact fun t ht => (h.normal y t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(h.normal y t ht).deriv]
    exact neg_nonpos.mpr (h.scalar.nonnegative hf (atHeight_mem (le_of_lt ht) y))

theorem Extension.stream_nonnegative (h : Extension H V) (hf : ∀ y, 0 ≤ boundary V y)
    (y : Space n) : 0 ≤ boundary H y := by
  apply le_of_tendsto (h.stream.vertical_limit y)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact h.monotone_vertical hf y le_rfl ht ht

theorem Extension.unique {K W : Upper n → ℝ} (h : Extension H V) (g : Extension K W)
    (he : boundary V = boundary W) : EqOn H K (upper n) ∧ EqOn V W (upper n) := by
  have hs := h.scalar.unique g.scalar he
  refine ⟨h.stream.unique g.stream ?_,hs⟩
  funext y
  let f := fun t => H (atHeight t y) - K (atHeight t y)
  have hp (s : ℝ) (hs' : 0 < s) : HasDerivAt f 0 s := by
    have hd := (h.normal y s hs').sub (g.normal y s hs')
    rw [hs (atHeight_mem hs'.le y),sub_self] at hd
    exact hd
  have hh : ∀ᶠ t in atTop, f t = f 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hc : ContinuousOn f (Icc 0 t) :=
      ((h.stream.vertical_continuous y).sub (g.stream.vertical_continuous y)).mono
        (fun _ hh => hh.1)
    obtain ⟨s,hs',he'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht hc (fun r hr => hp r hr.1)
    rw [sub_zero,eq_div_iff ht.ne',zero_mul] at he'
    exact sub_eq_zero.mp he'.symm
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_zero] using (h.stream.vertical_limit y).sub (g.stream.vertical_limit y)
  have heq : f =ᶠ[atTop] fun _ => f 0 := hh
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds heq).symm

end DSQG.Profile.Sheet
