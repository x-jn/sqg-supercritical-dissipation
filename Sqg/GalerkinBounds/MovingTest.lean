/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.IntegralTest
public import Sqg.GalerkinBounds.Moving
public import Sqg.Local

/-!
# A moving high-frequency criterion through the first singular time

The test works on the actual Fourier solution and on a sequence of
Galerkin boxes. The moving cutoff is independent of the approximating
box. It may tend to infinity at the endpoint of the test. The logarithmic
cost must have coefficient strictly below 1/24.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology MeasureTheory GalerkinBounds

variable {β ν S T A K : ℝ} {a : Field} {F : ℕ → History} {f : History} {P : ℝ → ℕ}

/-- The lower estimate has logarithmic coefficient two for the squared norm.
The low-frequency contribution consumes at most 48 A of that coefficient. -/
private theorem force_moving (a : Field) (hT : 0 < T) (hA : A < 1 / 24)
    (hK : 0 ≤ K) (M : ℝ) :
    ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T ∧ ∀ H W : ℝ,
      ((576 * (T-t))⁻¹)^2 < H →
      Real.log (H+1) - Real.log (sob 3 a+1) ≤
        48 * (W + (A * (Real.log T - Real.log (T-t)) + t * K) + t * lowAllowance 0 a) →
      M ≤ W := by
  let C := 48 * (M + A * Real.log T + T * K + T * lowAllowance 0 a) +
    2 * Real.log 576 + Real.log (sob 3 a+1)
  have hden : 0 < 2 - 48 * A := by linarith only [hA]
  have hnear := max_lt hT (sub_lt_self T (Real.exp_pos (-C / (2-48*A))))
  filter_upwards [Ioo_mem_nhdsLT hnear] with t ht
  obtain ⟨ht0,htn⟩ := max_lt_iff.mp ht.1
  have hp : 0 < T-t := sub_pos.mpr ht.2
  have hl : Real.log (T-t) < -C / (2-48*A) :=
    (Real.log_lt_iff_lt_exp hp).mpr (by linarith only [htn])
  have hsmall := (lt_div_iff₀ hden).mp hl
  dsimp only [C] at hsmall
  refine ⟨⟨ht0,ht.2⟩,?_⟩
  intro H W hH hlog
  have hpow := Real.log_le_log (by positivity)
    (hH.le.trans (le_add_of_nonneg_right zero_le_one))
  rw [Real.log_pow, Real.log_inv, Real.log_mul (by norm_num) hp.ne'] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have h1 := mul_le_mul_of_nonneg_right ht.2.le hK
  have h2 := mul_le_mul_of_nonneg_right ht.2.le (lowAllowance_nonneg 0 a)
  linarith only [hpow,hsmall,hlog,h1,h2]

theorem FiniteMaximal.moving_blowup_of_moments (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hP : Measurable P)
    (hA : A < 1 / 24) (hK : 0 ≤ K)
    (hcost : ∀ s ∈ Ico 0 T, tailMoment 0 (f s) ≤ tailMoment (P s) (f s) +
      (A * (T-s)⁻¹ + K)) :
    Tendsto (movingIntegral P f) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [force_moving a hf.1 hA hK M] with t ht
  obtain ⟨ht,hforce⟩ := ht
  have hs := hf.2.1 t ht.1 ht.2
  have hp : 0 < T-t := sub_pos.mpr ht.2
  have hr := hf.sob_three_rate hn.le ⟨ht.1.le,ht.2⟩
  have hlarge : ((576 * (T-t))⁻¹)^2 < sob 3 (f t) := (Real.lt_sqrt (by positivity)).mp hr
  have htail := tail_moving_of_moments ht.1 ht.2 (tail_cont_smooth hs 0) (moving_smooth hs hP)
    (fun x hx => hcost x ⟨hx.1,hx.2.trans_lt ht.2⟩)
  exact hforce _ _ hlarge ((hs.sob_log_tail hb hu hn 0).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left htail _) (by norm_num)))

theorem FiniteMaximal.moving_blowup (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hP : Measurable P)
    (hA : A < 1 / 24) (hK : 0 ≤ K)
    (hcost : ∀ s ∈ Ico 0 T, lowAllowance (P s) a ≤ A * (T-s)⁻¹ + K) :
    Tendsto (movingIntegral P f) (𝓝[<] T) atTop := by
  apply hf.moving_blowup_of_moments hb hu hn hP hA hK
  intro s hs
  have hx := hf.2.1 ((s+T)/2) (by linarith only [hs.1,hs.2]) (by linarith only [hs.2])
  have hi : s ∈ Icc 0 ((s+T)/2) := ⟨hs.1,by linarith only [hs.2]⟩
  exact (tail_zero_le (hx.rapid.atTime hi) (P s) (hx.mass_le hb hu hn hi)).trans
    (add_le_add_right (hcost s hs) _)

theorem FiniteMaximal.movingRadius_blowup (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hA : 0 < A)
    (hsmall : 5 * A * Real.sqrt (mass a) < 1 / 24) :
    Tendsto (movingIntegral (movingRadius A T) f) (𝓝[<] T) atTop :=
  hf.moving_blowup hb hu hn (movingRadius_measurable _ _) hsmall
    (by positivity : 0 ≤ 5 * Real.sqrt (mass a))
    (fun _ hs => movingRadius_cost _ hA.le hs.2)

private theorem galerkin_mass_bound {n : ℕ} (hg : Galerkin β ν a n f S) (ha : Rapid a)
    (hn : 0 ≤ ν) {s : ℝ} (hs : s ∈ Icc 0 S) : mass (f s) ≤ mass a := by
  refine le_trans (hg.mass_antitone hn (left_mem_Icc.mpr hg.pos.le) hs hs.1) ?_
  change mass (f 0) ≤ mass a
  rw [hg.initial]
  simpa only [mass,sob,weight,pow_zero,one_pow] using sob_cut_le ha 0 n

/-- At or beyond the first singularity the test diverges on every sufficiently
large box, even if all modes are discarded near the terminal time in each
single box. Only convergence at a fixed, strictly earlier time is used. -/
theorem FiniteMaximal.galerkin_moving_diverges (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) (hTS : T ≤ S) (hP : Measurable P)
    (hA0 : 0 ≤ A) (hA : A < 1 / 24) (hK : 0 ≤ K)
    (hcost : ∀ s ∈ Ico 0 S, lowAllowance (P s) a ≤ A * (S-s)⁻¹ + K) :
    Tendsto (fun n => movingIntegral P (F n) S) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨t,ht,hforce⟩ := (force_moving a hf.1 hA hK M).exists
  have hs := hf.2.1 t ht.1 ht.2
  have ha : Rapid a := by rw [← hs.initial]; exact hs.rapid.atTime ⟨le_rfl,ht.1.le⟩
  have htS := ht.2.le.trans hTS
  have g (n : ℕ) := GalerkinLimit.shorten (hg n) (t := t) ⟨ht.1,htS⟩
  have hconv := hs.galerkin_sob_tendsto hb hu hn g 3 (right_mem_Icc.mpr ht.1.le)
  have hp : 0 < T-t := sub_pos.mpr ht.2
  have hr := hf.sob_three_rate hn.le ⟨ht.1.le,ht.2⟩
  have hlarge : ((576 * (T-t))⁻¹)^2 < sob 3 (f t) := (Real.lt_sqrt (by positivity)).mp hr
  have hc (s : ℝ) (h : s ∈ Icc 0 t) : lowAllowance (P s) a ≤ A * (T-s)⁻¹ + K := by
    have hst := h.2.trans_lt ht.2
    refine (hcost s ⟨h.1,hst.trans_le hTS⟩).trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hst) (sub_le_sub_right hTS _)) hA0
  filter_upwards [hconv.eventually (Ioi_mem_nhds hlarge)] with n hN
  have htail := tail_moving_estimate ht.1 ht.2
    (fun s hx => ((g n).support s hx) ▸ rapid_cut n (F n s))
    (fun _ hx => galerkin_mass_bound (g n) ha hn.le hx)
    (tail_cont_box (g n) 0) (moving_box (g n) hP) hc
  refine le_trans (hforce (sob 3 (F n t)) (movingIntegral P (F n) t) hN ?_)
    (moving_box_mono (hg n) hP ⟨ht.1.le,htS⟩)
  exact ((g n).sob_log_tail ha hn.le 0).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left htail _) (by norm_num))

/-- An unconditional equivalence for each datum, with no smooth-existence
assumption on the tested interval. -/
theorem not_solves_iff_galerkin_moving_diverges (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (ha : Datum a) (hg : ∀ n, Galerkin β ν a n (F n) S)
    (hP : Measurable P) (hA0 : 0 ≤ A) (hA : A < 1 / 24) (hK : 0 ≤ K)
    (hcost : ∀ s ∈ Ico 0 S, lowAllowance (P s) a ≤ A * (S-s)⁻¹ + K) :
    (¬ ∃ f, Solves β ν a f S) ↔ Tendsto (fun n => movingIntegral P (F n) S) atTop atTop := by
  constructor
  · intro h
    rcases continuation hb hu hn ha with ⟨f,hf⟩ | ⟨T,f,hf,-⟩
    · exact (h ⟨f,(hf S (hg 0).pos).1⟩).elim
    · have hTS := le_of_not_gt (fun hst => h ⟨f,hf.2.1 S (hg 0).pos hst⟩)
      exact hf.galerkin_moving_diverges hb hu hn hg hTS hP hA0 hA hK hcost
  · rintro h ⟨g,hg'⟩
    obtain ⟨M,hM⟩ := hg'.galerkin_tail_bound hb hu hn hg
    obtain ⟨n,hgt⟩ := (h.eventually (eventually_gt_atTop M)).exists
    exact hgt.not_ge ((moving_box_le (hg n) hP).trans (hM n 0))

theorem not_solves_iff_galerkin_movingRadius_diverges (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (ha : Datum a) (hg : ∀ n, Galerkin β ν a n (F n) S)
    (hA : 0 < A) (hsmall : 5 * A * Real.sqrt (mass a) < 1 / 24) :
    (¬ ∃ f, Solves β ν a f S) ↔
      Tendsto (fun n => movingIntegral (movingRadius A S) (F n) S) atTop atTop :=
  not_solves_iff_galerkin_moving_diverges hb hu hn ha hg (movingRadius_measurable _ _)
    (by positivity) hsmall (by positivity : 0 ≤ 5 * Real.sqrt (mass a))
    (fun _ hs => movingRadius_cost _ hA.le hs.2)

end DSQG
