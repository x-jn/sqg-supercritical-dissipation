/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Basic
public import Sqg.Synthesis.Decay
public import Sqg.Rayleigh.Trace
import Mathlib.Tactic.FieldSimp

/-!
# Drift of the unit Fourier modes

A unit output on the square lattice has at least one input outside the unit
circle. Cauchy–Schwarz charges that input to the excess and the other to the
mass. Both energies decay at twice the unit damping rate. Projection onto
the final complex increment gives an integrating-factor estimate without
differentiating a norm at zero.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open Set

variable {β ν S t h A Y : ℝ} {a : Field} {f : History} {k : Mode}

private theorem gap_sum (ha : Datum a) :
    HasSum (fun p => gap p * ‖a p‖ ^ 2) (excess a) := by
  apply ((Rayleigh.mass_sum ha.2).sub (Rayleigh.ham_sum ha.2)).congr_fun
  intro p
  by_cases hp : p = 0
  · simp [hp, ha.1.1]
  rcases (one_le_radius hp).eq_or_lt with hr | hr
  · simp [gap, ← hr]
  · rw [gap, ite_eq_left hr, sub_mul, one_mul]

private theorem initial_gap (ha : Datum a) (hh : 0 < h) (ht : h ≤ 1/4) :
    excess a ≤ H h a := by
  refine hasSum_le ?_ (gap_sum ha) (ha.2.energy_series (w_bound hh ht)).hasSum
  intro p
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (gap_nonneg p) (one_le_pow₀ (one_le_rho h p))) (sq_nonneg _)

private theorem tail_sum (ha : Datum a) :
    ∃ L : ℝ, HasSum (fun p => ‖tailField a p‖ ^ 2) L ∧ L ≤ 4 * excess a := by
  have hs := (gap_sum ha).mul_left 4
  have hdom (p : Mode) : ‖tailField a p‖ ^ 2 ≤ 4 * (gap p * ‖a p‖ ^ 2) := by
    by_cases hp : p = 0
    · simp [hp, tailField, ha.1.1]
    rcases (one_le_radius hp).eq_or_lt with hr | hr
    · simp [tailField, gap, ← hr]
    rw [tailField, ite_eq_right hr.ne', ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (gap_lower hr)
  have ht := Summable.of_nonneg_of_le (fun p => sq_nonneg _) hdom hs.summable
  exact ⟨_, ht.hasSum, hasSum_le hdom ht.hasSum hs⟩

/-- Otherwise the integer dot product of k and p would be one half. -/
private theorem no_unit_pair (hk : radius k = 1) {p : Mode} (hp : radius p = 1) :
    radius (k-p) ≠ 1 := by
  intro hq
  have h₁ := radius_sq k
  have h₂ := radius_sq p
  have h₃ := radius_sq (k-p)
  rw [hk] at h₁
  rw [hp] at h₂
  rw [hq, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_sub] at h₃
  have hr : (2 : ℝ) * ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) = 1 := by
    linarith only [h₁, h₂, h₃]
  have hi : (2 : ℤ) * (k.1 * p.1 + k.2 * p.2) = 1 := by exact_mod_cast hr
  omega

private theorem input_bound (a : Field) (hk : radius k = 1) (p : Mode) :
    ‖interaction a a k p‖ ≤
      ‖tailField a p‖ * ‖a (k-p)‖ + ‖a p‖ * ‖tailField a (k-p)‖ := by
  have hc : |coupling p (k-p)| ≤ 1 := by
    simpa only [add_sub_cancel, hk] using Rayleigh.coupling_output p (k-p)
  rw [interaction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hc)
    (norm_nonneg _)).trans ?_
  by_cases hp : radius p = 1
  · simp [tailField, hp, no_unit_pair hk hp]
  · rw [tailField, ite_eq_right hp]
    exact le_add_of_nonneg_right (by positivity)

private theorem cross_sum {x y : Mode → ℝ} {X Y : ℝ}
    (hx : HasSum (fun p => x p ^ 2) X) (hy : HasSum (fun p => y p ^ 2) Y)
    (k : Mode) (s : Finset Mode) :
    (∑ p ∈ s, x p * y (k-p)) ≤ Real.sqrt X * Real.sqrt Y := by
  let e : Mode ≃ Mode := (show Function.Involutive (fun p : Mode => k-p) from
    fun p => sub_sub_cancel k p).toPerm _
  have hy' : HasSum (fun p => y (k-p) ^ 2) Y := e.hasSum_iff.mpr hy
  have h₁ := (hx.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hx.tsum_eq
  have h₂ := (hy'.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hy'.tsum_eq
  exact (Real.sum_mul_le_sqrt_mul_sqrt s x (fun p => y (k-p))).trans
    (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- No high norm enters the unit-output bound. -/
theorem unit_adv_bound (ha : Datum a) (hk : radius k = 1) :
    ‖adv a a k‖ ≤ 4 * Real.sqrt (mass a) * Real.sqrt (excess a) := by
  obtain ⟨L, ht, hl⟩ := tail_sum ha
  have hm := Rayleigh.mass_sum ha.2
  have hL : Real.sqrt L ≤ 2 * Real.sqrt (excess a) := by
    refine (Real.sqrt_le_sqrt hl).trans_eq ?_
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hs := (ha.2.summable_interaction ha.2 k).norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le ?_)
  intro s
  refine (Finset.sum_le_sum (fun p _ => input_bound a hk p)).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (cross_sum ht hm k s) (cross_sum hm ht k s)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg (mass a))]

private theorem exp_increment {g G : ℝ → ℂ} {C : ℝ}
    (hn : 0 < ν) (hC : 0 ≤ C)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt g (G s) (Icc 0 S) s)
    (hb : ∀ s ∈ Icc 0 S, ‖G s‖ ≤ C * Real.exp (-(ν*s))) (hi : t ∈ Icc 0 S) :
    ‖g t - g 0‖ ≤ C / ν * (1 - Real.exp (-(ν*t))) := by
  let x := g t - g 0
  let M (s : ℝ) := inner ℝ x (g s) + ‖x‖ * (C / ν) * Real.exp (-(ν*s))
  let D (s : ℝ) := inner ℝ x (G s) - ‖x‖ * (C * Real.exp (-(ν*s)))
  have hdM (s : ℝ) (hs : s ∈ Icc 0 S) : HasDerivWithinAt M (D s) (Icc 0 S) s := by
    have hi' := (hasDerivWithinAt_const s (Icc 0 S) x).inner ℝ (hd s hs)
    have he := (((hasDerivAt_id' s).const_mul ν).neg.exp.const_mul (‖x‖ * (C / ν)))
    refine (hi'.add he.hasDerivWithinAt).congr_deriv ?_
    rw [inner_zero_left, add_zero, Pi.neg_apply]
    unfold D
    field_simp
    ring
  have hm : AntitoneOn M (Icc 0 S) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hdM s hs).continuousWithinAt) (f' := D) ?_ ?_
    · exact fun s hs => (hdM s (interior_subset hs)).mono interior_subset
    · intro s hs
      exact sub_nonpos.mpr ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hb s (interior_subset hs)) (norm_nonneg _)))
  have hm' := hm (left_mem_Icc.mpr (hi.1.trans hi.2)) hi hi.1
  simp only [M, mul_zero, neg_zero, Real.exp_zero, mul_one] at hm'
  have hx : inner ℝ x (g t) - inner ℝ x (g 0) = ‖x‖ ^ 2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq x
  change ‖x‖ ≤ _
  rcases (norm_nonneg x).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (div_nonneg hC hn.le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn.le hi.1))))
  · apply le_of_mul_le_mul_left _ hz
    linarith only [hx, hm']

/-- The estimate controls the complex coefficient, including its phase,
after removing the linear damping. -/
theorem unit_mode_drift (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hk : radius k = 1) (hi : t ∈ Icc 0 S) :
    ‖Real.exp (ν*t) • f t k - a k‖ ≤
      4 * Real.sqrt (mass a) * Real.sqrt (excess a) / ν * (1 - Real.exp (-(ν*t))) := by
  have ha := hf.datum_at (left_mem_Icc.mpr hf.pos.le)
  rw [hf.initial] at ha
  let g (s : ℝ) := Real.exp (ν*s) • f s k
  let G (s : ℝ) := Real.exp (ν*s) • adv (f s) (f s) k
  have hd (s : ℝ) (hs : s ∈ Icc 0 S) : HasDerivWithinAt g (G s) (Icc 0 S) s := by
    have he := ((hasDerivAt_id' s).const_mul ν).exp
    refine (he.hasDerivWithinAt.smul (hf.mode_deriv s hs k)).congr_deriv ?_
    simp only [rhs, decayRate, hk, Real.one_rpow, mul_one, ← Complex.real_smul,
      smul_sub, smul_smul, sub_add_cancel, G]
  have hG (s : ℝ) (hs : s ∈ Icc 0 S) :
      ‖G s‖ ≤ 4 * Real.sqrt (mass a) * Real.sqrt (excess a) * Real.exp (-(ν*s)) := by
    have h₁ := Real.sqrt_le_sqrt (hf.mass_spectral_decay hb hu hn hs)
    have h₂ := Real.sqrt_le_sqrt (hf.excess_spectral_decay hb hu hn hs)
    rw [Real.sqrt_mul (Rayleigh.mass_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at h₁
    rw [Real.sqrt_mul (excess_nonneg ha.2), Real.sqrt_sq (Real.exp_pos _).le] at h₂
    unfold G
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := (unit_adv_bound (hf.datum_at hs) hk).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) h₂
        (Real.sqrt_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
    have he : Real.exp (ν*s) * Real.exp (-(ν*s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      _ = Real.exp (ν*s) * Real.exp (-(ν*s)) *
          (4 * Real.sqrt (mass a) * Real.sqrt (excess a) * Real.exp (-(ν*s))) := by ring
      _ = _ := by rw [he, one_mul]
  simpa only [g, mul_zero, Real.exp_zero, one_smul, hf.initial] using
    exp_increment hn (by positivity) hd hG hi

/-- Each unit mode can gain at most the product of the two initial
square-root energies divided by the viscosity. -/
theorem unit_mode_bound (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hk : radius k = 1) (hi : t ∈ Icc 0 S) :
    ‖f t k‖ ≤ ‖a k‖ + Real.sqrt (mass a) * Real.sqrt (excess a) / ν := by
  have h := (norm_sub_norm_le _ _).trans (unit_mode_drift hf hb hu hn hk hi)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hm := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp h) (Real.exp_pos (-(ν*t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn.le hi.1))
  have he' := mul_le_of_le_one_left (norm_nonneg (a k)) he
  have hq := mul_nonneg
    (show 0 ≤ Real.sqrt (mass a) * Real.sqrt (excess a) / ν by positivity)
    (sq_nonneg (2 * Real.exp (-(ν*t)) - 1))
  rw [mul_assoc 4, mul_div_assoc] at hm
  linarith only [hm, he', hq]

theorem transverse_drift (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hy : transverse a Y) (hi : t ∈ Icc 0 S) :
    transverse (f t) (Y + Real.sqrt (mass a) * Real.sqrt (excess a) / ν) := by
  intro k hk hk'
  exact (unit_mode_bound hf hb hu hn hk hi).trans (add_le_add (hy k hk hk') le_rfl)

theorem transverse_bound (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hh : 0 < h) (ht : h ≤ 1/4) (hA : 0 ≤ A)
    (hm : mass a ≤ A^2) (hy : transverse a Y) (hi : t ∈ Icc 0 S) :
    transverse (f t) (Y + A * Real.sqrt (H h a) / ν) := by
  have ha := hf.datum_at (left_mem_Icc.mpr hf.pos.le)
  rw [hf.initial] at ha
  have h₁ := (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq hA)
  have h₂ := Real.sqrt_le_sqrt (initial_gap ha hh ht)
  intro k hk hk'
  refine (unit_mode_bound hf hb hu hn hk hi).trans (add_le_add (hy k hk hk') ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul h₁ h₂
    (Real.sqrt_nonneg _) (by positivity)) hn.le

end DSQG.Shear
