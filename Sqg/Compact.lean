/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds
public import Sqg.Compact.Limit

/-!
# Passage from box Galerkin solutions to the full periodic equation

The time interval stays closed throughout. The cutoff eventually disappears
at each fixed output frequency. For this output the SQG symbol is bounded
independently of the input frequency, so a common summable majorant of order
zero suffices to pass the infinite convolution to the limit. Higher orders
give rapid decay of the resulting history.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace DSQG
namespace GalerkinLimit

theorem box_eventually (k : Mode) : ∀ᶠ n : ℕ in atTop, inBox n k := by
  filter_upwards [eventually_ge_atTop k.1.natAbs, eventually_ge_atTop k.2.natAbs]
    with n h₁ h₂
  unfold inBox
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact ⟨Int.ofNat_le.mpr h₁, Int.ofNat_le.mpr h₂⟩

theorem coupling_output_le (k p : Mode) : |coupling p (k - p)| ≤ radius k := by
  have he : wedge p (k - p) = wedge p k := by
    simp only [wedge, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ring
  unfold coupling
  rw [he]
  exact abs_coupling_le p k

private def envelope (b : Mode → ℝ) (k p : Mode) : ℝ :=
  radius k * b p * (∑' q, b q)

private theorem envelope_summable {b : Mode → ℝ} (hb : Summable b) (k : Mode) :
    Summable (envelope b k) :=
  (hb.mul_left (radius k)).mul_right _

private theorem envelope_bound {b : Mode → ℝ} (hb : Summable b) {a : Field}
    (ha : ∀ k, ‖a k‖ ≤ b k) (k p : Mode) :
    ‖interaction a a k p‖ ≤ envelope b k p := by
  have h0 (j : Mode) : 0 ≤ b j := (norm_nonneg _).trans (ha j)
  rw [interaction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul
    (mul_le_mul (coupling_output_le k p) (ha p) (norm_nonneg _) (radius_nonneg _))
    ((ha _).trans (hb.le_tsum _ (fun j _ => h0 j))) (norm_nonneg _)
    (mul_nonneg (radius_nonneg _) (h0 _))

private theorem rhs_bound {β ν : ℝ} {b : Mode → ℝ} (hb : Summable b) {a : Field}
    (ha : ∀ k, ‖a k‖ ≤ b k) (k : Mode) (n : ℕ) :
    ‖cut n (rhs β ν a) k‖ ≤
      (∑' p, envelope b k p) + ‖(decayRate β ν k : ℂ)‖ * b k := by
  have hcut : ‖cut n (rhs β ν a) k‖ ≤ ‖rhs β ν a k‖ := by
    by_cases h : inBox n k
    · simp [cut, h]
    · simp [cut, h]
  have hsum := envelope_summable hb k
  have hnorm : Summable (fun p => ‖interaction a a k p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (envelope_bound hb ha k) hsum
  refine hcut.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_tsum_le_tsum_norm hnorm).trans
      (hnorm.tsum_le_tsum (envelope_bound hb ha k) hsum)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)

/-- The order-zero estimate alone gives the infinite Fourier ODE, with an
actual sum at every time, even without higher-order Sobolev bounds. -/
theorem modes_of_galerkin_varying {β ν S : ℝ} {a : Field}
    {A : ℕ → Field} {F : ℕ → History} {N : ℕ → ℕ}
    (hg : ∀ n, Galerkin β ν (A n) (N n) (F n) S)
    {b : Mode → ℝ} (hb : Summable b)
    (h : ∀ n t, t ∈ Icc 0 S → ∀ k, ‖F n t k‖ ≤ b k)
    (u : Ultrafilter ℕ) (hu : Tendsto N (u : Filter ℕ) atTop)
    (ha : ∀ k, Tendsto (fun n => A n k) (u : Filter ℕ) (𝓝 (a k))) :
    ∃ f : History, f 0 = a ∧
      (∀ t ∈ Icc 0 S, RealMeanZero (f t)) ∧
      (∀ t ∈ Icc 0 S, ∀ k, ModeEquation β ν f S t k) ∧
      (∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun n => F n t k) (u : Filter ℕ) (𝓝 (f t k))) := by
  obtain ⟨f, hf⟩ := pointwise_limit h u
  have hbox (k : Mode) : ∀ᶠ n in (u : Filter ℕ), inBox (N n) k :=
    hu.eventually (box_eventually k)
  refine ⟨f, ?_, ?_, ?_, hf⟩
  · funext k
    have h₀ : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, (hg 0).pos.le⟩
    apply tendsto_nhds_unique_of_eventuallyEq (hf 0 h₀ k) (ha k)
    filter_upwards [hbox k] with n hn
    rw [(hg n).initial]
    simp [cut, hn]
  · intro t ht
    constructor
    · exact tendsto_nhds_unique_of_eventuallyEq (hf t ht 0) tendsto_const_nhds
        (Eventually.of_forall fun n => ((hg n).reality t ht).1)
    · intro k
      exact tendsto_nhds_unique_of_eventuallyEq (hf t ht (-k)) (hf t ht k).star
        (Eventually.of_forall fun n => ((hg n).reality t ht).2 k)
  · intro t ht k
    let 𝓕 := (u : Filter ℕ) ×ˢ 𝓝[Icc 0 S] t
    have hv (j : Mode) : Tendsto (fun z : ℕ × ℝ => F z.1 z.2 j) 𝓕 (𝓝 (f t j)) :=
      joint_of_bounded_derivative (convex_Icc _ _) ht
        (X := fun n r => F n r j)
        (Y := fun n r => cut (N n) (rhs β ν (F n r)) j)
        (fun n r hr => (hg n).ode r hr j)
        (fun n r hr => rhs_bound hb (h n r hr) j (N n)) (hf t ht j)
    have hmem : ∀ᶠ z : ℕ × ℝ in 𝓕, z.2 ∈ Icc 0 S :=
      tendsto_snd.eventually (show ∀ᶠ r in 𝓝[Icc 0 S] t, r ∈ Icc 0 S from self_mem_nhdsWithin)
    have ha : Tendsto (fun z : ℕ × ℝ => adv (F z.1 z.2) (F z.1 z.2) k) 𝓕
        (𝓝 (adv (f t) (f t) k)) := by
      apply tendsto_tsum_of_dominated_convergence
        (f := fun z : ℕ × ℝ => interaction (F z.1 z.2) (F z.1 z.2) k)
        (g := interaction (f t) (f t) k) (envelope_summable hb k)
      · intro p
        exact ((hv p).const_mul _).mul (hv (k - p))
      · filter_upwards [hmem] with z hz
        exact envelope_bound hb (h z.1 z.2 hz) k
    have hy : Tendsto (fun z : ℕ × ℝ => cut (N z.1) (rhs β ν (F z.1 z.2)) k) 𝓕
        (𝓝 (rhs β ν (f t) k)) := by
      have hr : Tendsto (fun z : ℕ × ℝ => rhs β ν (F z.1 z.2) k) 𝓕
          (𝓝 (rhs β ν (f t) k)) := ha.sub ((hv k).const_mul _)
      apply hr.congr'
      filter_upwards [tendsto_fst.eventually (hbox k)] with z hz
      simp [cut, hz]
    have hfbound (j : Mode) : ‖f t j‖ ≤ b j :=
      le_of_tendsto (hf t ht j).norm (Eventually.of_forall fun n => h n t ht j)
    have hs : Summable (interaction (f t) (f t) k) :=
      (envelope_summable hb k).of_norm_bounded (envelope_bound hb hfbound k)
    refine ⟨adv (f t) (f t) k, hs.hasSum, ?_⟩
    exact derivative_of_joint_convergence (convex_Icc _ _) ht
      (X := fun n r => F n r k) (Y := fun n r => cut (N n) (rhs β ν (F n r)) k)
      (f := fun r => f r k) (fun n r hr => (hg n).ode r hr k) (fun r hr => hf r hr k) hy

/-- The fixed-datum case of the order-zero limit. -/
theorem modes_of_galerkin {β ν S : ℝ} {a : Field} {F : ℕ → History} {N : ℕ → ℕ}
    (hg : ∀ n, Galerkin β ν a (N n) (F n) S)
    {b : Mode → ℝ} (hb : Summable b)
    (h : ∀ n t, t ∈ Icc 0 S → ∀ k, ‖F n t k‖ ≤ b k)
    (u : Ultrafilter ℕ) (hu : Tendsto N (u : Filter ℕ) atTop) :
    ∃ f : History, f 0 = a ∧
      (∀ t ∈ Icc 0 S, RealMeanZero (f t)) ∧
      (∀ t ∈ Icc 0 S, ∀ k, ModeEquation β ν f S t k) ∧
      (∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun n => F n t k) (u : Filter ℕ) (𝓝 (f t k))) :=
  modes_of_galerkin_varying (A := fun _ => a) hg hb h u hu (fun _ => tendsto_const_nhds)

end GalerkinLimit

/-- It suffices that the sizes tend to infinity along the chosen ultrafilter.
In particular, the cutoffs need not be consecutive. -/
theorem solves_of_galerkin_varying {β ν S : ℝ} {a : Field}
    {A : ℕ → Field} {F : ℕ → History} {N : ℕ → ℕ}
    (hg : ∀ n, Galerkin β ν (A n) (N n) (F n) S)
    (h : ∀ m : ℕ, ∃ b : Mode → ℝ, Summable b ∧ ∀ n t,
      t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k)
    (u : Ultrafilter ℕ) (hu : Tendsto N (u : Filter ℕ) atTop)
    (ha : ∀ k, Tendsto (fun n => A n k) (u : Filter ℕ) (𝓝 (a k))) :
    ∃ f : History, Solves β ν a f S ∧
      ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun n => F n t k) (u : Filter ℕ) (𝓝 (f t k)) := by
  obtain ⟨b, hb, h₀⟩ := h 0
  simp only [weight, pow_zero, one_mul] at h₀
  obtain ⟨f, hf, hr, he, hl⟩ := GalerkinLimit.modes_of_galerkin_varying hg hb h₀ u hu ha
  refine ⟨f, ⟨(hg 0).pos, hf, hr, ?_, he⟩, hl⟩
  intro m
  obtain ⟨c, hc, hmc⟩ := h m
  refine ⟨c, hc, ?_⟩
  intro t ht k
  exact le_of_tendsto ((hl t ht k).norm.const_mul (weight m k))
    (Eventually.of_forall fun n => hmc n t ht k)

/-- A fixed datum, projected onto possibly nonconsecutive boxes. -/
theorem solves_of_galerkin_sizes {β ν S : ℝ} {a : Field} {F : ℕ → History} {N : ℕ → ℕ}
    (hg : ∀ n, Galerkin β ν a (N n) (F n) S)
    (h : ∀ m : ℕ, ∃ b : Mode → ℝ, Summable b ∧ ∀ n t,
      t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k)
    (u : Ultrafilter ℕ) (hu : Tendsto N (u : Filter ℕ) atTop) :
    ∃ f : History, Solves β ν a f S ∧
      ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun n => F n t k) (u : Filter ℕ) (𝓝 (f t k)) :=
  solves_of_galerkin_varying (A := fun _ => a) hg h u hu (fun _ => tendsto_const_nhds)

/-- The Galerkin passage itself uses no sign or range assumption on the two
parameters. All such restrictions can be placed in the a priori estimates. -/
theorem solves_of_galerkin_with_limit {β ν S : ℝ} {a : Field} {F : ℕ → History}
    (hg : ∀ n, Galerkin β ν a n (F n) S)
    (h : ∀ m : ℕ, ∃ b : Mode → ℝ, Summable b ∧ ∀ n t,
      t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ f : History, Solves β ν a f S ∧
      ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun n => F n t k) (u : Filter ℕ) (𝓝 (f t k)) :=
  solves_of_galerkin_sizes (N := id) hg h u (tendsto_id.mono_left hu)

/-- Compactness step for the local theory at a fixed supercritical or critical
power and positive dissipation. -/
theorem solves_of_galerkin {β ν S : ℝ} (_hb : 0 < β) (_hu : β ≤ 1) (_hn : 0 < ν)
    {a : Field} {F : ℕ → History} (hg : ∀ n, Galerkin β ν a n (F n) S)
    (h : ∀ m : ℕ, ∃ b : Mode → ℝ, Summable b ∧ ∀ n t,
      t ∈ Icc 0 S → ∀ k, weight m k * ‖F n t k‖ ≤ b k) :
    ∃ f, Solves β ν a f S := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨f, hf, _⟩ := solves_of_galerkin_with_limit hg h u hu
  exact ⟨f, hf⟩

end DSQG
