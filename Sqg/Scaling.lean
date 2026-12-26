/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Equation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Positive rescaling of the scalar, time and dissipation

The transformation θ(t,x) ↦ c θ(c t,x) changes ν to cν.  Spatial periods
and the power β stay fixed.  We prove bijectivity on the exact closed-time
solution predicates before transferring the two lifespan questions.
-/

@[expose] public section

noncomputable section
namespace DSQG

open Set

variable {β ν c S T : ℝ} {a : Field} {f g : History}

def scaleField (c : ℝ) (a : Field) : Field := fun k => (c : ℂ) * a k

def scaleHistory (c : ℝ) (f : History) : History :=
  fun t => scaleField c (f (c * t))

theorem scaleField_comp (c d : ℝ) (a : Field) :
    scaleField c (scaleField d a) = scaleField (c * d) a := by
  funext k
  simp only [scaleField, Complex.ofReal_mul, mul_assoc]

theorem scaleHistory_comp (c d : ℝ) (f : History) :
    scaleHistory c (scaleHistory d f) = scaleHistory (c * d) f := by
  funext t
  simp only [scaleHistory, scaleField_comp, ← mul_assoc, mul_comm d c]

@[simp] theorem scaleField_one (a : Field) : scaleField 1 a = a := by
  funext k
  simp [scaleField]

@[simp] theorem scaleHistory_one (f : History) : scaleHistory 1 f = f := by
  funext t
  simp [scaleHistory]

theorem RealMeanZero.scale (ha : RealMeanZero a) (c : ℝ) :
    RealMeanZero (scaleField c a) := by
  refine ⟨by simp [scaleField, ha.1], fun k => ?_⟩
  simp only [scaleField, ha.2 k, Complex.star_def, map_mul, Complex.conj_ofReal]

theorem Rapid.scale (ha : Rapid a) (c : ℝ) : Rapid (scaleField c a) := by
  intro m
  refine ((ha m).mul_left ‖(c : ℂ)‖).congr (fun k => ?_)
  simp only [scaleField, norm_mul, mul_left_comm]

theorem Datum.scale (ha : Datum a) (c : ℝ) : Datum (scaleField c a) :=
  ⟨ha.1.scale c, ha.2.scale c⟩

private theorem scaleMapsTo (hc : 0 < c) (S : ℝ) :
    MapsTo (fun t => c * t) (Icc 0 (S / c)) (Icc 0 S) :=
  fun _ ht => ⟨mul_nonneg hc.le ht.1, (le_div_iff₀' hc).mp ht.2⟩

theorem UniformRapid.scale (h : UniformRapid f S) (hc : 0 < c) :
    UniformRapid (scaleHistory c f) (S / c) := by
  intro m
  obtain ⟨b, hb, hbnd⟩ := h m
  refine ⟨_, hb.mul_left ‖(c : ℂ)‖, fun t ht k => ?_⟩
  simp only [scaleHistory, scaleField, norm_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbnd _ (scaleMapsTo hc S ht) k) (norm_nonneg _)

/-- The same factor c² multiplies the time derivative, convolution and
dissipative term. The chain rule is within the transformed interval. -/
theorem ModeEquation.scale {t : ℝ} {k : Mode}
    (h : ModeEquation β ν f S (c * t) k) (hc : 0 < c) :
    ModeEquation β (c * ν) (scaleHistory c f) (S / c) t k := by
  obtain ⟨z, hsum, hd⟩ := h
  refine ⟨(c : ℂ)^2 * z, ?_, ?_⟩
  · refine (hsum.mul_left ((c : ℂ)^2)).congr_fun (fun p => ?_)
    simp only [interaction, scaleHistory, scaleField]
    ring
  · have hdil : HasDerivWithinAt (fun x => c * x) c (Icc 0 (S / c)) t := by
      simpa only [id_eq, mul_one] using
        (hasDerivWithinAt_id t (Icc 0 (S / c))).const_mul c
    have e : (c : ℂ)^2 * z - (decayRate β (c * ν) k : ℂ) * scaleHistory c f t k =
        (c : ℂ) * (c • (z - (decayRate β ν k : ℂ) * f (c * t) k)) := by
      simp only [scaleHistory, scaleField, decayRate, Complex.ofReal_mul, Complex.real_smul]
      ring
    rw [e]
    exact (hd.scomp t hdil (scaleMapsTo hc S)).const_mul (c : ℂ)

theorem Solves.scale (h : Solves β ν a f S) (hc : 0 < c) :
    Solves β (c * ν) (scaleField c a) (scaleHistory c f) (S / c) where
  pos := div_pos h.pos hc
  initial := by simp only [scaleHistory, mul_zero, h.initial]
  reality t ht := (h.reality _ (scaleMapsTo hc S ht)).scale c
  rapid := h.rapid.scale hc
  equation t ht k := (h.equation _ (scaleMapsTo hc S ht) k).scale hc

theorem Solves.unscale (h : Solves β (c * ν) (scaleField c a) g S) (hc : 0 < c) :
    Solves β ν a (scaleHistory c⁻¹ g) (c * S) := by
  simpa only [inv_mul_cancel_left₀ hc.ne', scaleField_comp, inv_mul_cancel₀ hc.ne',
    scaleField_one, div_inv_eq_mul, mul_comm S c] using h.scale (inv_pos.mpr hc)

theorem solves_scale_iff (hc : 0 < c) :
    Solves β (c * ν) (scaleField c a) (scaleHistory c f) (S / c) ↔ Solves β ν a f S := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [scaleHistory_comp, inv_mul_cancel₀ hc.ne', scaleHistory_one,
    mul_div_cancel₀ S hc.ne'] using h.unscale hc

private theorem recoverEqOn (hc : 0 < c)
    (h : EqOn (scaleHistory c⁻¹ g) f (Icc 0 (c * S))) :
    EqOn g (scaleHistory c f) (Icc 0 S) := by
  intro t ht
  have he := h (x := c * t) ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  simpa only [scaleHistory, inv_mul_cancel_left₀ hc.ne', scaleField_comp, mul_inv_cancel₀ hc.ne',
    scaleField_one] using congrArg (scaleField c) he

theorem UniqueThrough.scale (h : UniqueThrough β ν a f S) (hc : 0 < c) :
    UniqueThrough β (c * ν) (scaleField c a) (scaleHistory c f) (S / c) := by
  intro g hg
  refine recoverEqOn hc ?_
  rw [mul_div_cancel₀ S hc.ne']
  exact h _ (by simpa only [mul_div_cancel₀ S hc.ne'] using hg.unscale hc)

theorem FiniteMaximal.scale (h : FiniteMaximal β ν a f T) (hc : 0 < c) :
    FiniteMaximal β (c * ν) (scaleField c a) (scaleHistory c f) (T / c) := by
  refine ⟨div_pos h.1 hc, ?_, ?_⟩
  · intro S hs hst
    simpa only [mul_div_cancel_left₀ S hc.ne'] using
      (h.2.1 _ (mul_pos hc hs) ((lt_div_iff₀' hc).mp hst)).scale hc
  · intro S g hg
    obtain ⟨hlt, heq⟩ := h.2.2 _ _ (hg.unscale hc)
    exact ⟨(lt_div_iff₀' hc).mpr hlt, recoverEqOn hc heq⟩

theorem finiteMaximal_scale_iff (hc : 0 < c) :
    FiniteMaximal β (c * ν) (scaleField c a) (scaleHistory c f) (T / c) ↔
      FiniteMaximal β ν a f T := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [inv_mul_cancel_left₀ hc.ne', scaleField_comp, scaleHistory_comp,
    inv_mul_cancel₀ hc.ne', scaleField_one, scaleHistory_one, div_inv_eq_mul,
    div_mul_cancel₀ T hc.ne'] using h.scale (inv_pos.mpr hc)

theorem Global.scale (h : Global β ν a f) (hc : 0 < c) :
    Global β (c * ν) (scaleField c a) (scaleHistory c f) := by
  intro S hs
  obtain ⟨hsol, huni⟩ := h (c * S) (mul_pos hc hs)
  simpa only [mul_div_cancel_left₀ S hc.ne'] using And.intro (hsol.scale hc) (huni.scale hc)

theorem global_scale_iff (hc : 0 < c) :
    Global β (c * ν) (scaleField c a) (scaleHistory c f) ↔ Global β ν a f := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [inv_mul_cancel_left₀ hc.ne', scaleField_comp, scaleHistory_comp,
    inv_mul_cancel₀ hc.ne', scaleField_one, scaleHistory_one] using h.scale (inv_pos.mpr hc)

theorem LocalTheory.scale (h : LocalTheory β ν) (hc : 0 < c) : LocalTheory β (c * ν) := by
  intro a ha
  obtain ⟨S, f, hsol, huni⟩ := h _ (ha.scale c⁻¹)
  refine ⟨S / c, scaleHistory c f, ?_⟩
  simpa only [scaleField_comp, mul_inv_cancel₀ hc.ne', scaleField_one] using
    And.intro (hsol.scale hc) (huni.scale hc)

theorem localTheory_scale_iff (hc : 0 < c) : LocalTheory β (c * ν) ↔ LocalTheory β ν := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [inv_mul_cancel_left₀ hc.ne'] using h.scale (inv_pos.mpr hc)

theorem GoalA.scale (h : GoalA β ν) (hc : 0 < c) : GoalA β (c * ν) := by
  obtain ⟨a, ha, T, f, hm⟩ := h
  exact ⟨_, ha.scale c, _, _, hm.scale hc⟩

theorem goalA_scale_iff (hc : 0 < c) : GoalA β (c * ν) ↔ GoalA β ν := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [inv_mul_cancel_left₀ hc.ne'] using h.scale (inv_pos.mpr hc)

theorem GoalB.scale (h : GoalB β ν) (hc : 0 < c) : GoalB β (c * ν) := by
  intro a ha
  obtain ⟨f, hg⟩ := h _ (ha.scale c⁻¹)
  refine ⟨scaleHistory c f, ?_⟩
  simpa only [scaleField_comp, mul_inv_cancel₀ hc.ne', scaleField_one] using hg.scale hc

theorem goalB_scale_iff (hc : 0 < c) : GoalB β (c * ν) ↔ GoalB β ν := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [inv_mul_cancel_left₀ hc.ne'] using h.scale (inv_pos.mpr hc)

theorem goalA_iff_one (hν : 0 < ν) : GoalA β ν ↔ GoalA β 1 := by
  simpa only [mul_one] using goalA_scale_iff (β := β) (ν := 1) hν

theorem goalB_iff_one (hν : 0 < ν) : GoalB β ν ↔ GoalB β 1 := by
  simpa only [mul_one] using goalB_scale_iff (β := β) (ν := 1) hν

theorem problemA_iff_one : ProblemA ↔ GoalA target 1 :=
  ⟨fun h => h 1 one_pos, fun h _ hν => (goalA_iff_one hν).mpr h⟩

theorem problemB_iff_one : ProblemB ↔ GoalB target 1 :=
  ⟨fun h => h 1 one_pos, fun h _ hν => (goalB_iff_one hν).mpr h⟩

end DSQG
