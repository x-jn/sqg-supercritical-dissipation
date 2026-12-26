/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Stretch
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A fixed profile with nonvanishing transfer after every vertical stretch

The waves at (0,L) and (1,2L) force the initially empty mode (1,3L).
The amplitude of the forcing is at least half the squared input amplitude,
uniformly in L. The statements concern the actual physical coefficients.
-/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic.StretchExample
open Filter Topology

def p : Mode := (0,1)
def q : Mode := (1,2)
def r : Mode := (1,3)
def modes : Finset Mode := {p,-p,q,-q}
def a : Field := fun k => if k ∈ modes then 1 else 0

theorem datum : Datum a := by
  refine ⟨⟨?_, ?_⟩, fun _ => ?_⟩
  · simp [a, show (0 : Mode) ∉ modes by decide]
  · intro k
    have he : -k ∈ modes ↔ k ∈ modes := by
      simp only [modes, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
      tauto
    by_cases hk : k ∈ modes <;> simp [a, he, hk]
  · exact summable_of_ne_finset_zero (s := modes) fun k hk => by simp [a, hk]

theorem no_mean (k : Mode) (h : k.2 = 0) : a k = 0 := by
  have hk : k ∉ modes := by
    simp only [modes, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl) <;> norm_num [p,q] at h
  simp [a,hk]

def profile (x : Point) : ℝ := 2 * Real.cos x.2 + 2 * Real.cos (x.1 + 2 * x.2)

private theorem four (f : Mode → ℂ) :
    (∑ k ∈ modes, f k) = f p + (f (-p) + (f q + f (-q))) := by
  unfold modes
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

theorem profile_eq : profile = scalar a := by
  funext x
  have real_phase (k : Mode) :
      (phase k x).re = Real.cos ((k.1 : ℝ)*x.1 + (k.2 : ℝ)*x.2) := by
    simp [phase, Complex.exp_re]
  unfold scalar synth
  rw [tsum_eq_sum (s := modes) (fun k hk => by simp [a,hk]), four]
  simp only [a, show p ∈ modes by decide, show -p ∈ modes by decide,
    show q ∈ modes by decide, show -q ∈ modes by decide, ite_true, one_mul,
    Complex.add_re, phase_neg, Complex.star_def, Complex.conj_re, real_phase]
  norm_num [profile,p,q]
  ring

theorem smooth : SmoothDatum profile := profile_eq.symm ▸ datum.toSmoothDatum

theorem coeff_profile : coeff profile = a := by rw [profile_eq,datum.coeff_scalar]

/-- A finite bound independent of the covering degree, amplitude and dissipation. -/
def budget : ℝ :=
  max 1 (∑ k ∈ modes, (width 1 k + 1) * width 1 k ^ 5 * Real.exp (width 1 k) * ‖a k‖)

theorem budget_ge : 1 ≤ budget := le_max_left _ _

theorem budget_bound (s : Finset Mode) :
    (∑ k ∈ s, (width 1 k + 1) * width 1 k ^ 5 * Real.exp (width 1 k) *
      ‖coeff profile k‖) ≤ budget := by
  rw [coeff_profile, budget]
  apply le_trans _ (le_max_right _ _)
  let g (k : Mode) := (width 1 k + 1) * width 1 k ^ 5 * Real.exp (width 1 k) * ‖a k‖
  have hz (k : Mode) (hk : k ∉ modes) : g k = 0 := by simp [g,a,hk]
  have hs : Summable g := summable_of_ne_finset_zero (s := modes) hz
  change (∑ k ∈ s, g k) ≤ ∑ k ∈ modes, g k
  have hg : (∑' k, g k) = ∑ k ∈ modes, g k := tsum_eq_sum hz
  rw [← hg]
  exact hs.sum_le_tsum s fun _ _ => by unfold g width; positivity

variable {β ν S A : ℝ} {L : ℕ} {f : History}

def input (A : ℝ) (L : ℕ) (x : Point) : ℝ := A * profile (x.1,(L : ℝ) * x.2)

theorem prepared (hL : 2 ≤ L) (hn : 0 < ν)
    (hA : |A| ≤ speed β ν L / (2^50 * budget)) :
    SmoothDatum (input A L) ∧ Prepared β ν L (coeff (input A L)) :=
  stretch_prepared smooth (by rw [coeff_profile]; exact no_mean)
    budget_ge budget_bound hL hn hA

theorem coeff_input (A : ℝ) (hL : 0 < L) :
    coeff (input A L) = stretchField L A a := by
  rw [← coeff_profile]
  exact stretch_coeff smooth hL A

theorem absent (A : ℝ) (hL : 0 < L) : coeff (input A L) (stretchMode L r) = 0 := by
  rw [coeff_input A hL, stretchField_on hL]
  simp [a, show r ∉ modes by decide]

theorem waves (A : ℝ) (hL : 0 < L) :
    coeff (input A L) (stretchMode L p) = (A : ℂ) ∧
    coeff (input A L) (stretchMode L q) = (A : ℂ) := by
  simp [coeff_input A hL,stretchField_on hL,a,show p ∈ modes by decide,
    show q ∈ modes by decide]

private theorem mode_sub (L : ℕ) (j k : Mode) :
    stretchMode L j - stretchMode L k = stretchMode L (j-k) := by
  ext <;> simp [stretchMode, mul_sub]

private theorem pq (hL : 0 < L) :
    coupling (stretchMode L p) (stretchMode L q) = -1 := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  norm_num [p,q,stretchMode,coupling,wedge,radius,Real.sqrt_sq hp.le,
    neg_div, div_self hp.ne']

private theorem qp (L : ℕ) :
    coupling (stretchMode L q) (stretchMode L p) =
      (L : ℝ) / radius (stretchMode L q) := by
  rw [coupling]
  congr 1
  norm_num [p,q,stretchMode,wedge]

def magnitude (L : ℕ) (A : ℝ) := (1 - (L : ℝ) / radius (stretchMode L q)) * A^2

theorem magnitude_gt (hL : 0 < L) (hA : A ≠ 0) : A^2/2 < magnitude L A := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hsq : 2 * (L : ℝ) < radius (stretchMode L q) := by
    rw [radius, Real.lt_sqrt (by positivity)]
    norm_num [stretchMode,q]
    nlinarith
  have hr : 0 < radius (stretchMode L q) := lt_trans (by positivity) hsq
  have h : (L : ℝ) / radius (stretchMode L q) < 1/2 :=
    (div_lt_iff₀ hr).mpr (by linarith)
  unfold magnitude
  nlinarith only [mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hA)]

theorem transfer (hL : 0 < L) (A : ℝ) :
    adv (coeff (input A L)) (coeff (input A L)) (stretchMode L r) =
      ((-magnitude L A : ℝ) : ℂ) := by
  rw [coeff_input A hL]
  have hsup (k : Mode) (hk : k ∉ modes.image (stretchMode L)) :
      stretchField L A a k = 0 := by
    by_cases hk' : k ∈ Set.range (stretchMode L)
    · obtain ⟨i, rfl⟩ := hk'
      have hi : i ∉ modes := fun h => hk (Finset.mem_image_of_mem _ h)
      simp [stretchField_on hL,a,hi]
    exact stretchField_off _ _ hk'
  unfold adv
  rw [tsum_eq_sum (s := modes.image (stretchMode L)) (fun k hk => by
    simp [interaction,hsup _ hk]), Finset.sum_image (stretchMode_injective hL).injOn,
    four]
  simp only [interaction, mode_sub, stretchField_on hL,
    show r-p = q by decide, show r-q = p by decide, pq hL, qp, a,
    show p ∈ modes by decide, show -p ∈ modes by decide, show q ∈ modes by decide,
    show -q ∈ modes by decide, show r - (-p) ∉ modes by decide,
    show r - (-q) ∉ modes by decide, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero]
  unfold magnitude
  push_cast
  ring

theorem growth (hL : 0 < L) (hA : A ≠ 0) (hf : Solves β ν (coeff (input A L)) f S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (A^2/2) * t < ‖f t (stretchMode L r)‖ := by
  have hd : HasDerivWithinAt (fun t => f t (stretchMode L r))
      ((-magnitude L A : ℝ) : ℂ) (Set.Icc 0 S) 0 := by
    obtain ⟨z,hz,hd⟩ := hf.equation 0 ⟨le_rfl,hf.pos.le⟩ (stretchMode L r)
    have ht : z = ((-magnitude L A : ℝ) : ℂ) := by
      rw [← hz.tsum_eq,hf.initial]
      exact transfer hL A
    simpa only [ht,hf.initial,absent A hL,mul_zero,sub_zero] using hd
  have h := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Set.Ioc 0 S by simp)).mp (hd.mono Set.Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT hf.pos] at h
  have hM : A^2/2 < ‖((-magnitude L A : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact (magnitude_gt hL hA).trans_le (le_abs_self _)
  filter_upwards [h.norm.eventually_const_lt hM, self_mem_nhdsWithin] with t ht ht0
  have ht' : 0 < t := ht0
  simp only [slope_def_module,hf.initial,absent A hL,sub_zero,norm_smul,norm_inv,
    Real.norm_eq_abs,abs_of_pos ht',inv_mul_eq_div] at ht
  exact (lt_div_iff₀ ht').mp ht

/-- There is one fixed physical shape. For every strictly positive power the
allowable amplitude and initial transfer to an absent mode grow without bound.
The time interval for the slope comparison may depend on the covering degree. -/
theorem arbitrarily_large (hb : 0 < β) (hn : 0 < ν) (R : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ A : ℝ, 2 ≤ L ∧ R < A ∧
      SmoothDatum (input A L) ∧ Prepared β ν L (coeff (input A L)) ∧
      coeff (input A L) (stretchMode L p) = (A : ℂ) ∧
      coeff (input A L) (stretchMode L q) = (A : ℂ) ∧
      coeff (input A L) (stretchMode L r) = 0 ∧
      ∀ (S : ℝ) (f : History), Solves β ν (coeff (input A L)) f S →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), R * t < ‖f t (stretchMode L r)‖ := by
  have hB : 0 < budget := zero_lt_one.trans_le budget_ge
  have ht : Tendsto (fun L : ℕ => speed β ν L / (2^50 * budget)) atTop atTop := by
    have h := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (h.const_mul_atTop hn).atTop_div_const (by positivity)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_gt_atTop (max 2 R))]
    with L hL h
  let A := speed β ν L / (2^50 * budget)
  obtain ⟨hA,hR⟩ := max_lt_iff.mp (show max 2 R < A from h)
  have hp : 0 < A := by linarith
  have hL' : 0 < L := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hL
  have h0 := prepared (β := β) (A := A) hL hn (abs_of_pos hp).le
  exact ⟨A,hL,hR,h0.1,h0.2,(waves A hL').1,(waves A hL').2,absent A hL',
    fun _ _ hf => ((growth hL' hp.ne' hf).and self_mem_nhdsWithin).mono
      (fun _ h => (mul_lt_mul_of_pos_right (by nlinarith : R < A^2/2) h.2).trans h.1)⟩

end DSQG.Anisotropic.StretchExample
