/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Integral
public import Sqg.Compact.Criterion

/-!
# An integrated Fourier test on the Galerkin solutions

No choice of a convergent subsequence is part of the criterion. At and
after a finite maximal time the test diverges along the entire sequence of
box radii. The integrated moment may exclude an arbitrary fixed inner box.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology MeasureTheory GalerkinBounds

variable {β ν S T t : ℝ} {a : Field} {F : ℕ → History} {f : History} {n : ℕ}

theorem Galerkin.tail_mono (hg : Galerkin β ν a n f S) (ht : t ∈ Icc 0 S) (R : ℕ) :
    tailIntegral R f t ≤ tailIntegral R f S := by
  have hi : IntervalIntegrable (fun s => tailMoment R (f s)) volume 0 S :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hg.pos.le]; exact tail_cont_box hg R)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (fun _ => tailMoment_nonneg _ _)) hi

theorem Galerkin.tail_upper (hg : Galerkin β ν a n f S) {M : ℝ}
    (hM : ∀ s ∈ Icc 0 S, sob 3 (f s) ≤ M) (R : ℕ) :
    tailIntegral R f S ≤ S * (3 * Real.sqrt M) := by
  have hi : IntervalIntegrable (fun s => tailMoment R (f s)) volume 0 S :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hg.pos.le]; exact tail_cont_box hg R)
  refine le_trans (intervalIntegral.integral_mono_on hg.pos.le hi
    (intervalIntegrable_const (c := 3 * Real.sqrt M)) ?_) ?_
  · intro s hs
    have hr : Rapid (f s) := (hg.support s hs) ▸ rapid_cut n (f s)
    exact (tail_le_three hr R).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hM s hs)) (by norm_num))
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem Galerkin.log_bound_on (hg : Galerkin β ν a n f S) (ha : Rapid a)
    (hn : 0 ≤ ν) (R : ℕ) (ht : t ∈ Icc 0 S) :
    Real.log (sob 3 (f t) + 1) - Real.log (sob 3 a + 1) ≤
      48 * (tailIntegral R f S + S * lowAllowance R a) := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have hnon : 0 ≤ tailIntegral R f S := by
      simpa only [tailIntegral,intervalIntegral.integral_same] using
        hg.tail_mono (left_mem_Icc.mpr hg.pos.le) R
    have h0 : sob 3 (f 0) ≤ sob 3 a := by rw [hg.initial]; exact sob_cut_le ha _ _
    refine le_trans (sub_nonpos.mpr
      (Real.log_le_log (add_pos_of_nonneg_of_pos (sob_nonneg _ _) one_pos)
        (add_le_add_left h0 1))) ?_
    exact mul_nonneg (by norm_num) (add_nonneg hnon (mul_nonneg hg.pos.le (lowAllowance_nonneg _ _)))
  · have hshort := GalerkinLimit.shorten hg (t := t) ⟨h,ht.2⟩
    exact (hshort.sob_log_tail ha hn R).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hg.tail_mono ht R)
        (mul_le_mul_of_nonneg_right ht.2 (lowAllowance_nonneg _ _))) (by norm_num))

theorem Solves.galerkin_tail_bound (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) :
    ∃ M : ℝ, ∀ n R, tailIntegral R (F n) S ≤ M := by
  obtain ⟨M,hM⟩ := hf.galerkin_bound hb hu hn hg
  exact ⟨_,fun n R => (hg n).tail_upper (hM n) R⟩

theorem not_solves_iff_galerkin_tail_diverges (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ha : Rapid a) (hg : ∀ n, Galerkin β ν a n (F n) S) (R : ℕ) :
    (¬ ∃ f, Solves β ν a f S) ↔ Tendsto (fun n => tailIntegral R (F n) S) atTop atTop := by
  constructor
  · intro h
    have hdiv := (not_solves_iff_galerkin_diverges hb hu hn ha hg).mp h
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hdiv (Real.exp
      (48 * (M + S * lowAllowance R a) + Real.log (sob 3 a + 1)))] with n hn'
    obtain ⟨s,hs,hgt⟩ := hn'
    have hlog := Real.log_le_log (Real.exp_pos _)
      (hgt.le.trans (le_add_of_nonneg_right zero_le_one))
    rw [Real.log_exp] at hlog
    linarith only [hlog,(hg n).log_bound_on ha hn.le R hs]
  · rintro h ⟨g,hg'⟩
    obtain ⟨M,hM⟩ := hg'.galerkin_tail_bound hb hu hn hg
    obtain ⟨n,hgt⟩ := (h.eventually (eventually_gt_atTop M)).exists
    exact hgt.not_ge (hM n R)

theorem FiniteMaximal.galerkin_tail_diverges_iff (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) (R : ℕ) :
    Tendsto (fun n => tailIntegral R (F n) S) atTop atTop ↔ T ≤ S := by
  have hs := hf.2.1 (T/2) (half_pos hf.1) (half_lt_self hf.1)
  have ha : Rapid a := by rw [← hs.initial]; exact hs.rapid.atTime ⟨le_rfl,hs.pos.le⟩
  rw [← not_solves_iff_galerkin_tail_diverges hb hu hn ha hg R,
    not_solves_iff_galerkin_diverges hb hu hn ha hg]
  exact hf.galerkin_diverges_iff hb hu hn hg

end DSQG
