/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Spectrum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A common limit for the Fourier curves

Fix a filter finer than the tails. Pointwise convergence and a derivative bound
give joint convergence as the index tends along the filter and the time varies
in the closed interval. For derivatives converging jointly, the mean value
inequality on a small relative ball passes the equation to both endpoints.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace DSQG.GalerkinLimit

/-- Pointwise convergence at a time and a common Lipschitz bound suffice for
joint convergence as that time is approached from within the interval. -/
theorem joint_of_bounded_derivative {I : Set ℝ} (hI : Convex ℝ I)
    {ℓ : Filter ℕ} {t : ℝ} (ht : t ∈ I) {X Y : ℕ → ℝ → ℂ}
    (hd : ∀ n r, r ∈ I → HasDerivWithinAt (X n) (Y n r) I r)
    {C : ℝ} (hc : ∀ n r, r ∈ I → ‖Y n r‖ ≤ C)
    {v : ℂ} (hx : Tendsto (fun n => X n t) ℓ (𝓝 v)) :
    Tendsto (fun z : ℕ × ℝ => X z.1 z.2) (ℓ ×ˢ 𝓝[I] t) (𝓝 v) := by
  have hp : Tendsto (fun z : ℕ × ℝ => X z.1 t) (ℓ ×ˢ 𝓝[I] t) (𝓝 v) :=
    hx.comp tendsto_fst
  have hs : Tendsto (Prod.snd : ℕ × ℝ → ℝ) (ℓ ×ˢ 𝓝[I] t) (𝓝[I] t) :=
    tendsto_snd
  obtain ⟨h₁, h₂⟩ := tendsto_nhdsWithin_iff.mp hs
  have hsmall : Tendsto (fun z : ℕ × ℝ => C * ‖z.2 - t‖) (ℓ ×ˢ 𝓝[I] t) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp h₁).const_mul C
  have hdiff : Tendsto (fun z : ℕ × ℝ => X z.1 z.2 - X z.1 t) (ℓ ×ˢ 𝓝[I] t) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsmall
    filter_upwards [h₂] with z hz
    exact hI.norm_image_sub_le_of_norm_hasDerivWithin_le (hd z.1) (hc z.1) ht hz
  simpa only [sub_add_cancel, zero_add] using hdiff.add hp

/-- Pass to a derivative along any nontrivial filter using the mean value
inequality. All neighborhoods here are relative, including at the endpoints. -/
theorem derivative_of_joint_convergence {I : Set ℝ} (hI : Convex ℝ I)
    {ℓ : Filter ℕ} [ℓ.NeBot] {t : ℝ} (ht : t ∈ I) {X Y : ℕ → ℝ → ℂ}
    (hd : ∀ n r, r ∈ I → HasDerivWithinAt (X n) (Y n r) I r)
    {f : ℝ → ℂ} (hx : ∀ r ∈ I, Tendsto (fun n => X n r) ℓ (𝓝 (f r)))
    {v : ℂ} (hy : Tendsto (fun z : ℕ × ℝ => Y z.1 z.2) (ℓ ×ˢ 𝓝[I] t) (𝓝 v)) :
    HasDerivWithinAt f v I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨P, hP, Q, hQ, hnear⟩ :=
    eventually_prod_iff.mp (Metric.tendsto_nhds.mp hy ε hε)
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhdsWithin_iff.mp hQ
  let J := Metric.ball t δ ∩ I
  have hJ : Convex ℝ J := (convex_ball t δ).inter hI
  have htJ : t ∈ J := ⟨Metric.mem_ball_self hδ, ht⟩
  have hJmem : J ∈ 𝓝[I] t := Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hJmem] with s hs
  have hlim := (((hx s hs.2).sub (hx t ht)).sub_const ((s - t) • v)).norm
  apply le_of_tendsto hlim
  filter_upwards [hP] with n hn
  have hlin (r : ℝ) (hr : r ∈ J) :
      HasDerivWithinAt (fun x => X n x - x • v) (Y n r - v) J r := by
    have ha := (hd n r hr.2).mono (show J ⊆ I from inter_subset_right)
    simpa only [id_eq, one_smul, Pi.sub_def] using
      ha.sub ((hasDerivWithinAt_id r J).smul_const v)
  have hb (r : ℝ) (hr : r ∈ J) : ‖Y n r - v‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hnear hn (hδQ hr)).le
  have hmv := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hlin hb htJ hs
  rw [sub_smul, sub_sub_sub_comm]
  exact hmv

/-- A single ultrafilter works for every time and every mode. Compactness is
used only in closed balls in the scalar space ℂ. -/
theorem pointwise_limit {S : ℝ} {F : ℕ → History}
    {b : Mode → ℝ} (hb : ∀ n t, t ∈ Icc 0 S → ∀ k, ‖F n t k‖ ≤ b k)
    (u : Ultrafilter ℕ) :
    ∃ f : History, ∀ t ∈ Icc 0 S, ∀ k,
      Tendsto (fun n => F n t k) (u : Filter ℕ) (𝓝 (f t k)) := by
  refine ⟨fun t k => (u : Filter ℕ).limUnder (fun n => F n t k), ?_⟩
  intro t ht k
  apply tendsto_nhds_limUnder
  let v := u.map (fun n => F n t k)
  have hv : Metric.closedBall (0 : ℂ) (b k) ∈ v := by
    apply Ultrafilter.mem_map.mpr
    change {n | F n t k ∈ Metric.closedBall (0 : ℂ) (b k)} ∈ (u : Filter ℕ)
    apply Eventually.of_forall
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb n t ht k
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' v hv
  exact ⟨x, hx⟩

end DSQG.GalerkinLimit
