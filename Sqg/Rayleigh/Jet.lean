/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Difference
public import Sqg.GalerkinODE.Box
public import Sqg.Scaling

/-!
# Finite time-polynomials with rapidly decreasing Fourier coefficients

These are used solely to match a finite number of derivatives at a terminal
trace. No convergence of the resulting formal time series is required.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

open Set

variable {a b c : Field} {f g : History} {β ν T : ℝ}

theorem datum_smul (r : ℝ) (ha : Datum a) : Datum (r • a) := by
  have h : r • a = scaleField r a := by
    funext k
    simp only [Pi.smul_apply, Complex.real_smul, scaleField]
  rw [h]
  exact ha.scale _

theorem datum_add (ha : Datum a) (hb : Datum b) : Datum (a+b) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using datum_sub ha (datum_smul (-1:ℝ) hb)

private theorem real_adv (ha : RealMeanZero a) (hb : RealMeanZero b) :
    RealMeanZero (adv a b) := by
  constructor
  · simp [adv, interaction, GalerkinODE.coupling_neg_self]
  · intro k
    unfold adv
    rw [← (Equiv.neg Mode).tsum_eq (interaction a b (-k))]
    change (∑' p, interaction a b (-k) (-p)) =
      Complex.conjCLE (∑' p, interaction a b k p)
    rw [Complex.conjCLE.map_tsum]
    refine tsum_congr ?_
    intro p
    have he : -k - -p = -(k - p) := by rw [neg_sub_neg, neg_sub]
    change interaction a b (-k) (-p) = star (interaction a b k p)
    simp only [interaction, he, GalerkinODE.coupling_neg_neg, ha.2, hb.2]
    simp [star_mul, mul_comm, mul_left_comm]

theorem const_rapid (ha : Rapid a) (T : ℝ) : UniformRapid (fun _ => a) T :=
  fun m => ⟨_, ha m, fun _ _ _ => le_refl _⟩

theorem datum_adv (ha : Datum a) (hb : Datum b) : Datum (adv a b) :=
  ⟨real_adv ha.1 hb.1,
    ((const_rapid ha.2 0).adv (const_rapid hb.2 0)).atTime (left_mem_Icc.mpr le_rfl)⟩

theorem datum_rhs (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    Datum (rhs β ν a) :=
  ⟨GalerkinODE.rhs_real ha.1 β ν,
    ((const_rapid ha.2 0).rhs hb hu ν).atTime (left_mem_Icc.mpr le_rfl)⟩

def damp (β ν : ℝ) (a : Field) : Field :=
  fun k => (decayRate β ν k : ℂ) * a k

theorem datum_damp (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    Datum (damp β ν a) := by
  have h : damp β ν a = adv a a - rhs β ν a := by
    funext k
    simp [damp, rhs]
  rw [h]
  exact datum_sub (datum_adv ha ha) (datum_rhs ha hb hu ν)

theorem adv_add_left (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) :
    adv (a+b) c = adv a c + adv b c := by
  funext k
  rw [Pi.add_apply, adv, adv, adv, ← (ha.summable_interaction hc k).tsum_add
    (hb.summable_interaction hc k)]
  refine tsum_congr ?_
  intro p
  simp only [interaction, Pi.add_apply]
  ring

theorem adv_add_right (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) :
    adv a (b+c) = adv a b + adv a c := by
  funext k
  rw [Pi.add_apply, adv, adv, adv, ← (ha.summable_interaction hb k).tsum_add
    (ha.summable_interaction hc k)]
  refine tsum_congr ?_
  intro p
  simp only [interaction, Pi.add_apply]
  ring

theorem adv_scale_left (r : ℝ) (a b : Field) :
    adv (r • a) b = r • adv a b := by
  funext k
  simp only [adv, Pi.smul_apply, Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr ?_
  intro p
  simp only [interaction, Pi.smul_apply, Complex.real_smul]
  ring

theorem adv_scale_right (r : ℝ) (a b : Field) :
    adv a (r • b) = r • adv a b := by
  funext k
  simp only [adv, Pi.smul_apply, Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr ?_
  intro p
  simp only [interaction, Pi.smul_apply, Complex.real_smul]
  ring

/-- Finite sums built from constant data, scalar factors and powers of T-t. -/
inductive Jet (T : ℝ) : History → Prop where
  | const {a : Field} (ha : Datum a) : Jet T (fun _ => a)
  | add {f g : History} (hf : Jet T f) (hg : Jet T g) : Jet T (fun t => f t + g t)
  | scale {f : History} (hf : Jet T f) (r : ℝ) : Jet T (fun t => r • f t)
  | shift {f : History} (hf : Jet T f) : Jet T (fun t => (T-t) • f t)

theorem Jet.sub (hf : Jet T f) (hg : Jet T g) : Jet T (fun t => f t - g t) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Jet.power (hf : Jet T f) (N : ℕ) : Jet T (fun t => (T-t)^N • f t) := by
  induction N with
  | zero => simpa only [pow_zero, one_smul] using hf
  | succ n ih => simpa only [pow_succ', mul_smul] using ih.shift

theorem Jet.datum (hf : Jet T f) (u : ℝ) : Datum (f u) := by
  induction hf with
  | const h => exact h
  | add _ _ h₁ h₂ => exact datum_add h₁ h₂
  | scale _ _ h => exact datum_smul _ h
  | shift _ h => exact datum_smul _ h

private theorem uniform_factor (hf : UniformRapid f T) (r : ℝ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ t ∈ Icc 0 T, |r t| ≤ B) :
    UniformRapid (fun t => r t • f t) T := by
  intro m
  obtain ⟨u,hu,h⟩ := hf m
  refine ⟨_,hu.mul_left B,fun t ht k => ?_⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [mul_left_comm]
  exact mul_le_mul (hr t ht) (h t ht k)
    (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) hB

theorem Jet.uniform (hf : Jet T f) : UniformRapid f T := by
  induction hf with
  | const h => exact const_rapid h.2 _
  | add _ _ h₁ h₂ =>
    intro m
    obtain ⟨u,hu,h⟩ := h₁ m
    obtain ⟨v,hv,h'⟩ := h₂ m
    refine ⟨_,hu.add hv,fun t ht k => ?_⟩
    simp only [Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg m k)).trans ?_
    rw [mul_add]
    exact add_le_add (h _ ht _) (h' _ ht _)
  | scale _ r h => exact uniform_factor h (fun _ => r) (abs_nonneg _) (fun _ _ => le_rfl)
  | shift _ h =>
    refine uniform_factor h (fun t => T-t) (abs_nonneg T) (fun t ht => ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (sub_le_self _ ht.1).trans (le_abs_self _)

theorem Jet.derivative (hf : Jet T f) :
    ∃ d : History, Jet T d ∧ ∀ t k, HasDerivAt (fun s => f s k) (d t k) t := by
  induction hf with
  | const h =>
    refine ⟨fun _ => 0, Jet.const ?_, fun t k => hasDerivAt_const t _⟩
    simpa only [zero_smul] using datum_smul 0 h
  | add _ _ h₁ h₂ =>
    obtain ⟨u,hu,du⟩ := h₁
    obtain ⟨v,hv,dv⟩ := h₂
    exact ⟨_,hu.add hv,fun t k => (du t k).add (dv t k)⟩
  | scale _ r h =>
    obtain ⟨u,hu,du⟩ := h
    exact ⟨_,hu.scale r,fun t k => (du t k).const_smul r⟩
  | shift h ih =>
    obtain ⟨u,hu,du⟩ := ih
    refine ⟨_,hu.shift.add (h.scale (0-1)),fun t k => ?_⟩
    exact ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).smul (du t k)

theorem Jet.damping (hf : Jet T f) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    Jet T (fun t => damp β ν (f t)) := by
  induction hf with
  | const h => exact Jet.const (datum_damp h hb hu ν)
  | add _ _ h₁ h₂ =>
    convert h₁.add h₂ using 1
    funext t k
    simp only [damp, Pi.add_apply, mul_add]
  | scale _ r h =>
    convert h.scale r using 1
    funext t k
    simp only [damp, Pi.smul_apply, Complex.real_smul, mul_left_comm]
  | shift _ h =>
    convert h.shift using 1
    funext t k
    simp only [damp, Pi.smul_apply, Complex.real_smul, mul_left_comm]

theorem Jet.transport (hf : Jet T f) (hg : Jet T g) :
    Jet T (fun t => adv (f t) (g t)) := by
  induction hf with
  | const h =>
    induction hg with
    | const h' => exact Jet.const (datum_adv h h')
    | add h₁ h₂ ih₁ ih₂ =>
      convert ih₁.add ih₂ using 1
      funext t
      exact adv_add_right h.2 (h₁.datum t).2 (h₂.datum t).2
    | scale _ r ih =>
      convert ih.scale r using 1
      funext t
      exact adv_scale_right _ _ _
    | shift _ ih =>
      convert ih.shift using 1
      funext t
      exact adv_scale_right _ _ _
  | add h₁ h₂ ih₁ ih₂ =>
    convert ih₁.add ih₂ using 1
    funext t
    exact adv_add_left (h₁.datum t).2 (h₂.datum t).2 (hg.datum t).2
  | scale _ r ih =>
    convert ih.scale r using 1
    funext t
    exact adv_scale_left _ _ _
  | shift _ ih =>
    convert ih.shift using 1
    funext t
    exact adv_scale_left _ _ _

theorem Jet.vectorField (hf : Jet T f) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    Jet T (fun t => rhs β ν (f t)) :=
  (hf.transport hf).sub (hf.damping hb hu ν)

end DSQG.Rayleigh
