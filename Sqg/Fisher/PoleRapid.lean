/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Example

/-!
# Rapid decay for the explicit harmonic lifts

Differentiation in logarithmic radius preserves a family of exponential
quotients. A common exponential bound for its generators controls every
Schwartz seminorm of the angular slices and scalar trace.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher.Pole

open Real Set
open scoped SchwartzMap ContDiff

private def mode (φ p : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  exp (p*t) / P φ t ^ (n+1)

private inductive Modes : RFun → Prop where
  | basic {φ p : ℝ} {n : ℕ} (hφ : φ ∈ Icc (0:ℝ) (π/2))
      (h₁ : 1/2 ≤ p) (h₂ : p + 1/2 ≤ 2*(n+1:ℝ)) : Modes (mode φ p n)
  | add {f g : RFun} (hf : Modes f) (hg : Modes g) : Modes (f + g)
  | scale (a : ℝ) {f : RFun} (hf : Modes f) : Modes (a • f)

private theorem mode_deriv {φ : ℝ} (hφ : φ ∈ Icc (0:ℝ) (π/2)) (p t : ℝ) (n : ℕ) :
    HasDerivAt (mode φ p n)
      (p * mode φ p n t + (-(n+1:ℝ)) *
        ((2*sin φ) * mode φ (p+1) (n+1) t + 2 * mode φ (p+2) (n+1) t)) t := by
  have hp : HasDerivAt (P φ) (2*exp t*sin φ + 2*exp t^2) t := by
    have h := ((((hasDerivAt_exp t).const_mul 2).mul_const (sin φ)).const_add 1).add
      ((hasDerivAt_exp t).pow 2)
    convert h using 1
    · rfl
    norm_num
    ring
  have hn : (P φ ^ (n+1)) t ≠ 0 := pow_ne_zero _ (P_pos hφ t).ne'
  have hu := ((hasDerivAt_const_mul (x := t) p).exp).div (hp.pow (n+1)) hn
  have hP := (P_pos hφ t).ne'
  convert hu using 1
  · rfl
  simp only [mode, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show (p+1)*t = p*t+t by ring, show (p+2)*t = p*t+(t+t) by ring, exp_add, pow_succ]
  field_simp
  ring

private theorem Modes.closed {f : RFun} (h : Modes f) :
    ∃ u : RFun, Modes u ∧ ∀ t, HasDerivAt f (u t) t := by
  induction h with
  | @basic φ p n hφ h₁ h₂ =>
    refine ⟨p • mode φ p n + (-(n+1:ℝ)) •
        ((2*sin φ) • mode φ (p+1) (n+1) + (2:ℝ) • mode φ (p+2) (n+1)), ?_,
      fun t => mode_deriv hφ p t n⟩
    exact .add (.scale _ (.basic hφ h₁ h₂)) (.scale _ (.add
      (.scale _ (.basic hφ (by linarith) (by push_cast; linarith)))
      (.scale _ (.basic hφ (by linarith) (by push_cast; linarith)))))
  | add _ _ ih ik =>
    obtain ⟨u, hu, du⟩ := ih
    obtain ⟨v, hv, dv⟩ := ik
    exact ⟨u + v, hu.add hv, fun t => (du t).add (dv t)⟩
  | scale a _ ih =>
    obtain ⟨u, hu, du⟩ := ih
    exact ⟨a • u, hu.scale a, fun t => (du t).const_mul a⟩

private theorem Modes.iterate {f : RFun} (h : Modes f) (n : ℕ) :
    Modes (iteratedDeriv n f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    obtain ⟨u, hu, du⟩ := ih.closed
    rw [iteratedDeriv_succ, show deriv (iteratedDeriv n f) = u from
      funext fun t => (du t).deriv]
    exact hu

private theorem mode_bound {φ p : ℝ} {n : ℕ} (hφ : φ ∈ Icc (0:ℝ) (π/2))
    (h₁ : 1/2 ≤ p) (h₂ : p + 1/2 ≤ 2*(n+1:ℝ)) (t : ℝ) :
    |mode φ p n t| ≤ exp (-|t|/2) := by
  have hp := P_pos hφ t
  have hs := sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans (half_le_self pi_pos.le))
  have hnn : 0 ≤ 2*exp t*sin φ := by positivity
  rw [mode, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    calc
      _ ≤ exp (-t/2) * exp (((n+1 : ℕ) : ℝ)*(t+t)) := by
        rw [← exp_add, exp_le_exp]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h₂ ht]
      _ ≤ _ := by
        rw [exp_natCast_mul, exp_add, ← pow_two]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
          (show exp t ^ 2 ≤ P φ t by unfold P; linarith) _) (exp_pos _).le
  · rw [abs_of_nonpos ht, neg_neg]
    have hP : 1 ≤ P φ t := by unfold P; linarith [sq_nonneg (exp t)]
    exact (exp_le_exp.mpr (show p*t ≤ t/2 by nlinarith)).trans
      (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hP))

private theorem Modes.bound {f : RFun} (h : Modes f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C * exp (-|t|/2) := by
  induction h with
  | basic hφ h₁ h₂ =>
    exact ⟨1, zero_le_one, fun t => by rw [one_mul]; exact mode_bound hφ h₁ h₂ t⟩
  | add _ _ ih ik =>
    obtain ⟨a, ha, ba⟩ := ih
    obtain ⟨b, hb, bb⟩ := ik
    refine ⟨a+b, add_nonneg ha hb, fun t => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ba t) (bb t))
  | scale a _ ih =>
    obtain ⟨b, hb, bb⟩ := ih
    refine ⟨|a| * b, by positivity, fun t => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bb t) (abs_nonneg _)

private theorem pow_decay (k : ℕ) (t : ℝ) :
    |t| ^ k * exp (-|t|/2) ≤ 2 ^ k * (k.factorial:ℝ) := by
  have h := pow_div_factorial_le_exp (x := |t|/2) (by positivity) k
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

private theorem Modes.rapid {f : RFun} (h : Modes f) : Rapid f := by
  have hs : ContDiff ℝ ∞ f := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro n _
    obtain ⟨u, _, hu⟩ := (h.iterate n).closed
    exact fun t => (hu t).differentiableAt
  have hd (k n : ℕ) : ∃ C : ℝ, ∀ t, ‖t‖ ^ k * ‖iteratedFDeriv ℝ n f t‖ ≤ C := by
    obtain ⟨C, hc, hh⟩ := (h.iterate n).bound
    refine ⟨C * (2^k * k.factorial), fun t => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_abs, norm_eq_abs]
    calc
      _ ≤ |t|^k * (C * exp (-|t|/2)) :=
        mul_le_mul_of_nonneg_left (hh t) (by positivity)
      _ = C * (|t|^k * exp (-|t|/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_decay k t) hc
  let u : 𝓢(ℝ, ℝ) := ⟨f, hs, hd⟩
  exact ⟨u.postcompCLM Complex.ofRealCLM, fun t => rfl⟩

theorem rapid_center : Rapid (center (V 0)) := by
  have h0 : (0:ℝ) ∈ Icc 0 (π/2) := ⟨le_rfl, by positivity⟩
  have he : center (V 0) = (2:ℝ) • mode 0 (1/2) 1 := by
    funext t
    simp only [center, V, D, mode, P, sin_zero, Pi.smul_apply, smul_eq_mul]
    norm_num
    rw [show 1/2*t = t/2 by ring]
    ring
  rw [he]
  exact (Modes.scale 2 (.basic h0 le_rfl (by norm_num))).rapid

theorem rapid_W (φ : ℝ) (hφ : φ ∈ Icc (0:ℝ) (π/2)) : Rapid (W φ) := by
  have he : W φ = (-cos φ) •
      ((2*sin φ) • mode φ (1/2) 0 + mode φ (3/2) 0) := by
    funext t
    simp only [W, mode, Pi.smul_apply, Pi.add_apply, smul_eq_mul, zero_add, pow_one]
    have hp := (P_pos hφ t).ne'
    rw [show 1/2*t = -t/2+t by ring, show 3/2*t = -t/2+(t+t) by ring]
    simp only [exp_add]
    field_simp
    unfold P
    ring
  rw [he]
  exact (Modes.scale _ (.add (.scale _ (.basic hφ le_rfl (by norm_num)))
    (.basic hφ (by norm_num) (by norm_num)))).rapid

end DSQG.Fisher.Pole
