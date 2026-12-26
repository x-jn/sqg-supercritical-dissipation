/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Fourier
public import Sqg.Differentiation
public import Sqg.Transport.Series
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# All time derivatives in periodic Fourier variables

The operations of addition, Fourier multiplication of at most first order
and bilinear advection generate a class of histories. Each has uniform
rapid decay. If the initial history solves SQG then the derivative of each
generated history is again generated. This provides all mixed derivatives
without assuming them in the notion of solution.
-/

@[expose] public section
noncomputable section
namespace DSQG.SmoothLift

open Set
variable {f g h g' h' : History} {a : Field} {S β ν : ℝ}

def TimeDerivative (g g' : History) (S : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun s => g s k) (g' t k) (Icc 0 S) t

private theorem interaction_bound (hg : UniformRapid g S) (hh : UniformRapid h S) (k : Mode) :
    ∃ u : Mode → ℝ, Summable u ∧ ∀ t ∈ Icc 0 S, ∀ p, ‖interaction (g t) (h t) k p‖ ≤ u p := by
  obtain ⟨u, hu, hgu⟩ := hg 0
  obtain ⟨v, hv, hhv⟩ := hh 1
  have hi : Function.Injective (fun p : Mode => (p, k - p)) :=
    fun _ _ e => congrArg Prod.fst e
  refine ⟨_, (hu.abs.mul_of_nonneg hv.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).comp_injective hi,
    fun t ht p => ?_⟩
  refine (norm_interaction_le _ _ _ _).trans ?_
  have hu' : ‖g t p‖ ≤ u p := by simpa using hgu t ht p
  have hv' : radius (k - p) * ‖h t (k - p)‖ ≤ v (k - p) := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _)) ?_
    simpa using hhv t ht (k - p)
  exact mul_le_mul (hu'.trans (le_abs_self _)) (hv'.trans (le_abs_self _))
    (mul_nonneg (radius_nonneg _) (norm_nonneg _)) (abs_nonneg _)

theorem TimeDerivative.adv (dg : TimeDerivative g g' S) (dh : TimeDerivative h h' S)
    (hg : UniformRapid g S) (hh : UniformRapid h S)
    (hg' : UniformRapid g' S) (hh' : UniformRapid h' S) :
    TimeDerivative (fun t => DSQG.adv (g t) (h t))
      (fun t => DSQG.adv (g' t) (h t) + DSQG.adv (g t) (h' t)) S := by
  intro t ht k
  obtain ⟨u, hu, h₁⟩ := interaction_bound hg' hh k
  obtain ⟨v, hv, h₂⟩ := interaction_bound hg hh' k
  have hs₁ := (hg'.atTime ht).summable_interaction (hh.atTime ht) k
  have hs₂ := (hg.atTime ht).summable_interaction (hh'.atTime ht) k
  simp only [Pi.add_apply, DSQG.adv, ← hs₁.tsum_add hs₂]
  refine hasDerivWithinAt_tsum_of_majorant
    (f := fun s => interaction (g s) (h s) k)
    (g := fun s p => interaction (g' s) (h s) k p + interaction (g s) (h' s) k p)
    (convex_Icc _ _) (hu.add hv)
    (fun s hs => (hg.atTime hs).summable_interaction (hh.atTime hs) k) ?_ ?_ ht
  · intro s hs p
    exact ((dg s hs p).const_mul (coupling p (k-p) : ℂ)).mul (dh s hs (k-p))
  · intro s hs p
    exact (norm_add_le _ _).trans (add_le_add (h₁ s hs p) (h₂ s hs p))

/-- Finite expressions generated from a single history. -/
inductive Generated (f : History) : History → Prop where
  | base : Generated f f
  | plus {g h : History} : Generated f g → Generated f h → Generated f (g + h)
  | mult {g : History} (c : Mode → ℂ) (C : ℝ) (hC : 0 ≤ C)
      (hc : ∀ k, ‖c k‖ ≤ C * (1 + radius k)) :
      Generated f g → Generated f (fun t k => c k * g t k)
  | conv {g h : History} : Generated f g → Generated f h →
      Generated f (fun t => adv (g t) (h t))

theorem Generated.rapid (hg : Generated f g) (hf : UniformRapid f S) : UniformRapid g S := by
  induction hg with
  | base => exact hf
  | @plus g h _ _ ig ih =>
    intro m
    obtain ⟨u, hu, hgu⟩ := ig m
    obtain ⟨v, hv, hhv⟩ := ih m
    refine ⟨_, hu.add hv, fun t ht k => ?_⟩
    have hm := weight_nonneg m k
    simp only [Pi.add_apply]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hm) ?_
    rw [mul_add]
    exact add_le_add (hgu t ht k) (hhv t ht k)
  | @mult g c C hC hc _ ig =>
    intro m
    obtain ⟨u, hu, hgu⟩ := ig (m + 1)
    refine ⟨_, hu.mul_left C, fun t ht k => ?_⟩
    rw [norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)) (weight_nonneg m k)) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hgu t ht k) hC)
    rw [pow_succ]
    ring
  | conv _ _ ig ih => exact ig.adv ih

theorem Generated.dx (hg : Generated f g) : Generated f (fun t => DSQG.dx (g t)) := by
  refine Generated.mult (fun k => Complex.I * (k.1 : ℂ)) 1 zero_le_one (fun k => ?_) hg
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
  exact (abs_fst_le_radius k).trans (le_add_of_nonneg_left zero_le_one)

theorem Generated.dy (hg : Generated f g) : Generated f (fun t => DSQG.dy (g t)) := by
  refine Generated.mult (fun k => Complex.I * (k.2 : ℂ)) 1 zero_le_one (fun k => ?_) hg
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
  exact (abs_snd_le_radius k).trans (le_add_of_nonneg_left zero_le_one)

theorem Generated.neg (hg : Generated f g) : Generated f (fun t => -g t) := by
  have hm := Generated.mult (fun _ => (-1 : ℂ)) 1 zero_le_one
    (fun k => by simpa using radius_nonneg k) hg
  convert! hm using 1
  funext t k
  simp

theorem Generated.potential (hg : Generated f g) :
    Generated f (fun t => DSQG.potential (g t)) := by
  have hc (k : Mode) : ‖(radius k : ℂ)⁻¹‖ ≤ 1 * (1 + radius k) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg k), one_mul]
    by_cases hk : k = 0
    · simp [hk]
    exact (inv_le_one_of_one_le₀ (one_le_radius hk)).trans
      (le_add_of_nonneg_right (radius_nonneg _))
  convert! Generated.mult (fun k => (radius k : ℂ)⁻¹) 1 zero_le_one hc hg using 1
  funext t k
  exact div_eq_inv_mul _ _

theorem Generated.diss (hg : Generated f g) (hb : 0 < β) (hu : β ≤ 1) :
    Generated f (fun t => DSQG.diss β (g t)) := by
  refine Generated.mult (fun k => ((radius k ^ β : ℝ) : ℂ)) 1 zero_le_one (fun k => ?_) hg
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _),
    one_mul]
  calc
    _ ≤ (1 + radius k) ^ β := Real.rpow_le_rpow (radius_nonneg _)
      (le_add_of_nonneg_left zero_le_one) hb.le
    _ ≤ (1 + radius k) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (radius_nonneg _)) hu
    _ = _ := Real.rpow_one _

theorem Generated.derivative (hg : Generated f g) (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) :
    ∃ g' : History, Generated f g' ∧ TimeDerivative g g' S := by
  induction hg with
  | base =>
    have h : Generated f f := .base
    have hc (k : Mode) : ‖(ν : ℂ)‖ ≤ |ν| * (1 + radius k) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (radius_nonneg _))
    refine ⟨_, (h.conv h).plus (Generated.mult (fun _ => (ν : ℂ)) |ν| (abs_nonneg _) hc
      (h.diss hb hu)).neg, fun t ht k => ?_⟩
    obtain ⟨z, hz, hd⟩ := hf.equation t ht k
    simpa only [Pi.add_apply, Pi.neg_apply, adv, hz.tsum_eq, DSQG.diss, decayRate, Complex.ofReal_mul,
      mul_assoc, sub_eq_add_neg] using! hd
  | @plus g h _ _ ig ih =>
    obtain ⟨g', hg', dg⟩ := ig
    obtain ⟨h', hh', dh⟩ := ih
    exact ⟨_, hg'.plus hh', fun t ht k => (dg t ht k).add (dh t ht k)⟩
  | @mult g c C hC hc _ ig =>
    obtain ⟨g', hg', dg⟩ := ig
    exact ⟨_, hg'.mult c C hC hc, fun t ht k => (dg t ht k).const_mul (c k)⟩
  | @conv g h hg hh ig ih =>
    obtain ⟨g', hg', dg⟩ := ig
    obtain ⟨h', hh', dh⟩ := ih
    exact ⟨_, (hg'.conv hh).plus (hg.conv hh'),
      dg.adv dh (hg.rapid hf.rapid) (hh.rapid hf.rapid)
        (hg'.rapid hf.rapid) (hh'.rapid hf.rapid)⟩

end DSQG.SmoothLift
