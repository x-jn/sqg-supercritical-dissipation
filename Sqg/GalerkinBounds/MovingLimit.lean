/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.MovingTest
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of moving Fourier tails on a smooth prefix

The cutoff need only be measurable. Two applications of dominated
convergence are separate, first in the frequency variable and then in
time. The terminal singularity is never part of the smooth prefix.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology MeasureTheory GalerkinBounds GalerkinLimit

variable {β ν S T : ℝ} {a : Field} {F : ℕ → History} {f : History} {P : ℝ → ℕ}

theorem Solves.galerkin_tail_limit (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) {s : ℝ} (hs : s ∈ Icc 0 S) (R : ℕ) :
    Tendsto (fun n => tailMoment R (F n s)) atTop (𝓝 (tailMoment R (f s))) := by
  obtain ⟨M,hM⟩ := hf.galerkin_bound hb hu hn hg
  have ha : Rapid a := by rw [← hf.initial]; exact hf.rapid.atTime ⟨le_rfl,hf.pos.le⟩
  have hd := majorants (N := id) hg ha hn.le hM
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hlu
  obtain ⟨g,hsol,hl⟩ := solves_of_galerkin_varying (A := fun _ => a) (N := id)
    (a := a) hg hd u (tendsto_id.mono_left hlu) (fun _ => tendsto_const_nhds)
  obtain ⟨b,hsum,hbnd⟩ := hd 1
  rw [← hf.unique hb hu hn g hsol hs]
  apply tendsto_tsum_of_dominated_convergence
    (f := fun n k => tailWeight R k * ‖F n s k‖)
    (g := fun k => tailWeight R k * ‖g s k‖) hsum
  · exact fun k => (hl s hs k).norm.const_mul _
  · refine Eventually.of_forall (fun n k => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (tailWeight_nonneg _ _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (tailWeight_le _ _) (norm_nonneg _)).trans (hbnd n s hs k)

theorem Solves.galerkin_moving_limit (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) (hP : Measurable P) :
    Tendsto (fun n => movingIntegral P (F n) S) atTop (𝓝 (movingIntegral P f S)) := by
  obtain ⟨M,hM⟩ := hf.galerkin_bound hb hu hn hg
  have hi : uIoc 0 S ⊆ Icc 0 S := by rw [uIoc_of_le hf.pos.le]; exact Ioc_subset_Icc_self
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun n s => tailMoment (P s) (F n s)) (f := fun s => tailMoment (P s) (f s))
    (fun _ => 3 * Real.sqrt M)
  · exact Eventually.of_forall (fun n =>
      (intervalIntegrable_iff.mp (moving_box (hg n) hP)).aestronglyMeasurable)
  · refine Eventually.of_forall (fun n => Eventually.of_forall (fun s hs => ?_))
    have hr : Rapid (F n s) := ((hg n).support s (hi hs)) ▸ rapid_cut n (F n s)
    rw [Real.norm_eq_abs,abs_of_nonneg (tailMoment_nonneg _ _)]
    exact (tail_le_three hr _).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hM n s (hi hs))) (by norm_num))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun s hs => hf.galerkin_tail_limit hb hu hn hg (hi hs) _)

theorem FiniteMaximal.transfer_moving (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hg : ∀ n, Galerkin β ν a n (F n) S) (hTS : T ≤ S) (hP : Measurable P)
    (hdiv : Tendsto (movingIntegral P f) (𝓝[<] T) atTop) :
    Tendsto (fun n => movingIntegral P (F n) S) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hf.1
  obtain ⟨t,ht,hgt⟩ := (hnear.and (hdiv.eventually (eventually_gt_atTop M))).exists
  have htS := ht.2.le.trans hTS
  have g (n : ℕ) := shorten (hg n) (t := t) ⟨ht.1,htS⟩
  have hl := (hf.2.1 t ht.1 ht.2).galerkin_moving_limit hb hu hn g hP
  filter_upwards [hl.eventually (Ioi_mem_nhds hgt)] with n h
  exact (le_of_lt h).trans (moving_box_mono (hg n) hP ⟨ht.1.le,htS⟩)

end DSQG
