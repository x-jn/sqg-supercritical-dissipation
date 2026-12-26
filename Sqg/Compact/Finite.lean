/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Compact.Euler
public import Sqg.GalerkinODE
public import Sqg.GalerkinBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Explicit constants for finite projected experiments

Every expression in the experiment uses a finite sum or finite recursion.
The finite-dimensional state consists of complex coordinates on a square
Fourier box. Symmetrizing them removes any constraint on those coordinates.
-/

@[expose] public section
noncomputable section

open Set

namespace DSQG.FiniteTest
open GalerkinODE GalerkinBounds

variable {β ν R M : ℝ} {n : ℕ} {x y : Space n} {a : Field} {f : History}

/-- Symmetrized initial vector, with mean removed. -/
def start (x : Space n) : Space n := restrict n (field x)

/-- Finite expression for the projected drift. -/
def drift (β ν : ℝ) (n : ℕ) (x : Space n) : Space n := fun k =>
  (∑ p ∈ box n, interaction (field x) (field x) k.val p) -
    (decayRate β ν k.val : ℂ) * field x k.val

/-- The squared order-three energy on the projected state. -/
def value (x : Space n) : ℝ :=
  ∑ k ∈ box n, weight 3 k ^ 2 * ‖field x k‖ ^ 2

/-- A finite upper bound for the local Lipschitz constant of the drift. -/
def slope (β ν R : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ box n, ((∑ p ∈ box n, |coupling p (k-p)| * (R+R)) + |decayRate β ν k|)

/-- An energy error multiplier for the box sup norm. -/
def gain (R : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ box n, weight 3 k ^ 2 * (R+R)

theorem slope_nonneg (β ν : ℝ) (hr : 0 ≤ R) (n : ℕ) : 0 ≤ slope β ν R n :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (abs_nonneg _)

theorem gain_nonneg (hr : 0 ≤ R) (n : ℕ) : 0 ≤ gain R n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem continuous_start (n : ℕ) : Continuous (start (n := n)) :=
  continuous_pi fun i => (project n i.val).continuous

theorem drift_eq (β ν : ℝ) (n : ℕ) : drift β ν n = vector β ν n := by
  funext x i
  exact congrArg (fun z => z - (decayRate β ν i.val : ℂ) * field x i.val)
    (adv_box (field_support x) i.val).symm

theorem continuous_drift (β ν : ℝ) (n : ℕ) : Continuous (drift β ν n) :=
  (drift_eq β ν n).symm ▸ (vector_smooth β ν n).continuous

theorem drift_zero (β ν : ℝ) (n : ℕ) : drift β ν n 0 = 0 := by
  funext k
  simp [drift, field, interaction]

theorem continuous_value (n : ℕ) : Continuous (value (n := n)) := by
  unfold value field
  exact continuous_finsetSum _ fun k _ => continuous_const.mul ((project n k).continuous.norm.pow 2)

theorem value_eq (x : Space n) : value x = sob 3 (field x) :=
  (energy_box (field_support x) _).symm

private theorem read_le (x : Space n) (k : Mode) : ‖read n k x‖ ≤ ‖x‖ := by
  by_cases hk : k ∈ box n
  · simpa only [GalerkinODE.read, dite_eq_left hk, ContinuousLinearMap.proj_apply] using
      (norm_le_pi_norm x ⟨k,hk⟩)
  · simp [GalerkinODE.read, hk]

theorem field_le (x : Space n) (k : Mode) : ‖field x k‖ ≤ ‖x‖ := by
  by_cases hk : k = 0
  · simp [hk, (field_real x).1]
  rw [field_apply _ _ hk, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (read n k x) (star (read n (-k) x))
  rw [norm_star] at h
  linarith only [h, read_le x k, read_le x (-k)]

theorem field_sub_le (x y : Space n) (k : Mode) :
    ‖field x k - field y k‖ ≤ ‖x-y‖ := by
  simpa only [field, map_sub] using field_le (x-y) k

private theorem interaction_sub_le (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (k p : Mode) :
    ‖interaction (field x) (field x) k p - interaction (field y) (field y) k p‖ ≤
      (|coupling p (k-p)| * (R+R)) * ‖x-y‖ := by
  have h : field x p * field x (k-p) - field y p * field y (k-p) =
      field x p * (field x (k-p) - field y (k-p)) +
        (field x p - field y p) * field y (k-p) := by ring
  rw [interaction, interaction, mul_assoc, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_comm ‖field x p - field y p‖]
  exact add_le_add
    (mul_le_mul ((field_le x p).trans hx) (field_sub_le x y _) (norm_nonneg _)
      ((norm_nonneg _).trans hx))
    (mul_le_mul ((field_le y _).trans hy) (field_sub_le x y p) (norm_nonneg _)
      ((norm_nonneg _).trans hy))

theorem drift_sub_le (β ν : ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖drift β ν n x - drift β ν n y‖ ≤ slope β ν R n * ‖x-y‖ := by
  have hr := (norm_nonneg _).trans hx
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (slope_nonneg β ν hr n) (norm_nonneg _))).mpr
  intro k
  have hk : ((∑ p ∈ box n, |coupling p (k.val-p)| * (R+R)) + |decayRate β ν k.val|) ≤
      slope β ν R n := by
    exact Finset.single_le_sum (f := fun r => ((∑ p ∈ box n, |coupling p (r-p)| * (R+R)) +
      |decayRate β ν r|)) (fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => by positivity) (abs_nonneg _)) k.property
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  rw [Pi.sub_apply, drift, drift, sub_sub_sub_comm, ← Finset.sum_sub_distrib,
    ← mul_sub, add_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => interaction_sub_le hx hy _ p)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (field_sub_le _ _ _) (abs_nonneg _)

theorem value_sub_le (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |value x - value y| ≤ gain R n * ‖x-y‖ := by
  rw [value, value, ← Finset.sum_sub_distrib, gain, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mul_le_mul (add_le_add ((field_le x k).trans hx) ((field_le y k).trans hy))
    ((abs_norm_sub_norm_le _ _).trans (field_sub_le x y k)) (abs_nonneg _)
    (add_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy))

/-- The exact finite-matrix solution stays more than a unit below the
radius M+2 whenever its initial squared order-three norm is bounded by M. -/
theorem restrict_bound (hg : Galerkin β ν a n f 1) (hn : 0 ≤ ν)
    (hm : sob 3 (f 0) ≤ M) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖restrict n (f t)‖ + 1 ≤ M+2 := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hr : Rapid (f 0) := (hg.support 0 hz) ▸ rapid_cut n (f 0)
  have h0 : mass (f 0) ≤ M := by
    simpa only [mass, sob, weight, pow_zero, one_pow] using
      (sob_mono hr (by decide : 0 ≤ 3)).trans hm
  have hM : 0 ≤ M := (sob_nonneg _ _).trans hm
  have hle : boxMass n (f t) ≤ M := by
    rw [boxMass_eq (hg.support _ ht)]
    exact (hg.mass_antitone hn hz ht ht.1).trans h0
  have hh : ‖restrict n (f t)‖ ≤ M+1 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M+1)).mpr
    intro k
    have h : ‖f t k.val‖ ^ 2 ≤ M := (Finset.single_le_sum
      (f := fun i => ‖f t i‖ ^ 2) (fun _ _ => sq_nonneg _) k.property).trans hle
    change ‖f t k.val‖ ≤ M+1
    nlinarith only [h, sq_nonneg (‖f t k.val‖-1)]
  linarith only [hh]

theorem restrict_deriv (hg : Galerkin β ν a n f 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s => restrict n (f s)) (drift β ν n (restrict n (f t))) (Icc 0 1) t := by
  rw [drift_eq, vector, field_restrict n (hg.reality t ht), hg.support t ht]
  apply hasDerivWithinAt_pi.mpr
  intro k
  have hd := hg.ode t ht k.val
  rw [cut, ite_eq_left (mem_box.mp k.property)] at hd
  exact hd

/-- The energy tested after N arithmetic steps at a time t. -/
def score (β ν : ℝ) (N : ℕ) (t : ℝ) (x : Space n) : ℝ :=
  value (iterate (drift β ν n) (t/N) (start x) N)

theorem continuous_score (β ν : ℝ) (n N : ℕ) :
    Continuous (fun p : ℝ × Space n => score β ν N p.1 p.2) := by
  exact (continuous_value n).comp ((continuous_iterate (continuous_drift β ν n) N).comp
    ((continuous_fst.div_const _).prodMk ((continuous_start n).comp continuous_snd)))

/-- The finite expression controls the exact order-three energy error. -/
theorem score_bound (hg : Galerkin β ν (field x) n f 1) (hn : 0 ≤ ν)
    (hm : value x ≤ M) {t : ℝ} (ht : t ∈ Icc 0 1) {N : ℕ} (hN : 0 < N)
    (he : defect (slope β ν (M+2) n) (M+2) (1/N) N ≤ 1) :
    |sob 3 (f t) - score β ν N t x| ≤
      gain (M+2) n * defect (slope β ν (M+2) n) (M+2) (1/N) N := by
  let u (s : ℝ) := restrict n (f s)
  let y := iterate (drift β ν n) (t/N) (start x) N
  have h0 : f 0 = field x := hg.initial.trans (field_support x)
  have hM : sob 3 (f 0) ≤ M := by rwa [h0, ← value_eq]
  have hr : 0 ≤ M+2 := add_nonneg ((sob_nonneg _ _).trans hM) (by norm_num)
  have hu (r : ℝ) (h : r ∈ Icc 0 1) : ‖u r‖ + 1 ≤ M+2 := restrict_bound hg hn hM h
  have herr := error_bound (u := u) (V := drift β ν n)
    (slope_nonneg β ν hr n) hr (fun _ _ => drift_sub_le β ν) (drift_zero β ν n)
    (fun _ hs => restrict_deriv hg hs) hu ht hN he
  rw [show u 0 = start x by unfold u start; rw [h0]] at herr
  have hy : ‖y‖ ≤ M+2 := by
    have h := norm_sub_norm_le y (u t)
    rw [norm_sub_rev] at h
    exact (sub_le_iff_le_add'.mp (h.trans (herr.trans he))).trans (hu t ht)
  have hv : value (u t) = sob 3 (f t) := by
    unfold u
    rw [value_eq, field_restrict n (hg.reality t ht), hg.support t ht]
  rw [← hv]
  exact (value_sub_le ((le_add_of_nonneg_right zero_le_one).trans (hu t ht)) hy).trans
    (mul_le_mul_of_nonneg_left herr (gain_nonneg hr n))

end DSQG.FiniteTest
