/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE.Energy

/-!
# Existence for every box and every finite time interval

The length of the Picard step may depend on the cutoff. The restart radius is
fixed by the initial squared mass in that box.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set GalerkinODE
open scoped NNReal

theorem Galerkin.segment {β ν S : ℝ} {a : Field} {n : ℕ} {f : History}
    (hf : Galerkin β ν a n f S) : Segment β ν n 0 S f :=
  ⟨hf.reality,hf.support,hf.ode⟩

/-- The box projection leaves the scalar energy identity exact. -/
theorem Galerkin.mass_deriv {β ν S : ℝ} {a : Field} {n : ℕ} {f : History}
    (hf : Galerkin β ν a n f S) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => mass (f s)) (-2 * ν * massLoss β (f t)) (Icc 0 S) t :=
  (hf.segment.mass_deriv ht).congr_of_mem
    (fun s hs => (boxMass_eq (hf.support s hs)).symm) ht

theorem Galerkin.mass_antitone {β ν S : ℝ} {a : Field} {n : ℕ} {f : History}
    (hf : Galerkin β ν a n f S) (hn : 0 ≤ ν) :
    AntitoneOn (fun s => mass (f s)) (Icc 0 S) := by
  intro s hs t ht hst
  change mass (f t) ≤ mass (f s)
  rw [← boxMass_eq (hf.support t ht), ← boxMass_eq (hf.support s hs)]
  exact hf.segment.mass_antitone hn hs ht hst

/-- The Galerkin ODE is complete forward in time for every nonnegative viscosity.
Only the finitely many initial Fourier coefficients in the box are used. -/
theorem galerkin_exists_nonneg {β ν : ℝ} (hn : 0 ≤ ν) {a : Field}
    (ha : RealMeanZero a) (n : ℕ) {S : ℝ} (hS : 0 < S) :
    ∃ f, Galerkin β ν a n f S := by
  let R := (Real.sqrt (boxMass n a)).toNNReal
  obtain ⟨δ,hδ,hstep⟩ := segment_step β ν n R
  have extend (t : ℝ) (ht : 0 ≤ t) {f : History} (hi : f 0 = cut n a)
      (hf : Segment β ν n 0 t f) :
      ∃ g : History, g 0 = cut n a ∧ Segment β ν n 0 (t + δ) g := by
    have hT : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
    have hle : boxMass n (f t) ≤ boxMass n a := by
      calc
        _ ≤ boxMass n (f 0) := hf.mass_antitone hn ⟨le_rfl,ht⟩ hT ht
        _ = boxMass n a := by rw [hi,boxMass_cut]
    obtain ⟨g,hg₀,hg⟩ := hstep t (f t) (hf.reality t hT) (restrict_le hle)
    have hfg : f t = g t := ((hf.support t hT).symm.trans hg₀.symm)
    obtain ⟨h,hh₀,hh⟩ := hf.join hg ht (le_add_of_nonneg_right hδ.le) hfg
    exact ⟨h,hh₀.trans hi,hh⟩
  have pieces (m : ℕ) :
      ∃ f : History, f 0 = cut n a ∧ Segment β ν n 0 (((m : ℝ) + 1) * δ) f := by
    induction m with
    | zero =>
      simpa using hstep 0 a ha (restrict_le (n := n) (a := a) le_rfl)
    | succ m ih =>
      obtain ⟨f,hi,hf⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      exact extend _ (by positivity) hi hf
  obtain ⟨m,hm⟩ := exists_nat_gt (S / δ)
  obtain ⟨f,hi,hf⟩ := pieces m
  have hle : S ≤ ((m : ℝ) + 1) * δ :=
    (div_le_iff₀ hδ).mp (hm.le.trans (le_add_of_nonneg_right zero_le_one))
  have hseg := hf.subset (Icc_subset_Icc_right hle)
  exact ⟨f,hS,hi,hseg.reality,hseg.support,hseg.ode⟩

/-- Existence of a Galerkin approximation with the prescribed classical datum. -/
theorem galerkin_exists {β ν : ℝ} (_hb : 0 < β) (_hu : β ≤ 1) (hn : 0 < ν)
    {a : Field} (ha : Datum a) (n : ℕ) {S : ℝ} (hS : 0 < S) :
    ∃ f, Galerkin β ν a n f S :=
  galerkin_exists_nonneg hn.le ha.1 n hS

end DSQG
