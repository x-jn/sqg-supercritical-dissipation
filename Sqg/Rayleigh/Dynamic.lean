/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Static
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A decreasing frequency quotient and exclusion of finite-time extinction

For each comparison radius C the exponentially weighted signed energy
mass − C ham is decreasing. Taking C at any earlier time bounds the subsequent
quotient. A separate inequality for the Hamiltonian then proves its positivity
up to and including every regular endpoint.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set

variable {a : Field} {f : History} {β ν S C s t : ℝ}

private theorem exp_slope {d t : ℝ} :
    HasDerivAt (fun u => Real.exp (d * u)) (Real.exp (d * t) * d) t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).exp

/-- A signed energy with an explicitly differentiated integrating factor. -/
def weightedGap (β ν C : ℝ) (f : History) (t : ℝ) : ℝ :=
  Real.exp (2 * ν * C ^ β * t) * (mass (f t) - C * ham (f t))

theorem Solves.weightedGap_deriv (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (C : ℝ) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (weightedGap β ν C f)
      (-(2 * ν * Real.exp (2 * ν * C ^ β * t)) *
       (massLoss β (f t) - C * hamLoss β (f t) -
         C ^ β * (mass (f t) - C * ham (f t)))) t := by
  have h := (exp_slope (t := t) (d := 2 * ν * C ^ β)).mul
    ((hf.mass_deriv hb hu ht).sub ((hf.ham_deriv hb hu ht).const_mul C))
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply]
    ring

theorem Solves.weightedGap_antitone (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hC : 0 ≤ C) :
    AntitoneOn (weightedGap β ν C f) (Icc 0 S) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (show ContinuousOn (weightedGap β ν C f) (Icc 0 S) from
      (continuousOn_const.mul continuousOn_id).rexp.mul
        ((hf.mass_continuous hb hu).sub (continuousOn_const.mul (hf.ham_continuous hb hu))))
    (f' := fun t => -(2 * ν * Real.exp (2 * ν * C ^ β * t)) *
      (massLoss β (f t) - C * hamLoss β (f t) -
        C ^ β * (mass (f t) - C * ham (f t)))) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hf.weightedGap_deriv hb hu C ht).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (sub_nonneg.mpr (Rayleigh.dispersion (hf.datum_at (Ioo_subset_Icc_self ht)) hb hu hC))

/-- Stronger than monotonicity of the quotient, this needs no nonvanishing
assumption. The comparison mass inequality propagates from any earlier time. -/
theorem Solves.rayleigh_barrier (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hC : 0 ≤ C) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (hst : s ≤ t)
    (hsC : mass (f s) ≤ C * ham (f s)) : mass (f t) ≤ C * ham (f t) := by
  have h := hf.weightedGap_antitone hb hu hn hC hs ht hst
  have hs' : weightedGap β ν C f s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hsC)
  have ht' := h.trans hs'
  unfold weightedGap at ht'
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right ht' (Real.exp_pos _)

theorem Solves.mass_le_rayleigh_mul_ham (hf : Solves β ν a f S) (hb : 0 < β)
    (hu : β ≤ 1) (hn : 0 < ν) (hne : a ≠ 0) (ht : t ∈ Icc 0 S) :
    mass (f t) ≤ rayleigh a * ham (f t) := by
  have ha := hf.datum_at (left_mem_Icc.mpr hf.pos.le)
  rw [hf.initial] at ha
  exact hf.rayleigh_barrier hb hu hn (zero_le_one.trans (Rayleigh.one_le ha hne))
    (left_mem_Icc.mpr hf.pos.le) ht ht.1 (by rw [hf.initial, Rayleigh.quotient_mul ha])

theorem Solves.ham_lower (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hne : a ≠ 0) (ht : t ∈ Icc 0 S) :
    Real.exp (-(2 * ν * rayleigh a ^ β * t)) * ham a ≤ ham (f t) := by
  have ha := hf.datum_at (left_mem_Icc.mpr hf.pos.le)
  rw [hf.initial] at ha
  have hp := zero_lt_one.trans_le (Rayleigh.one_le ha hne)
  let d := 2 * ν * rayleigh a ^ β
  have hmono : MonotoneOn (fun u => Real.exp (d*u) * ham (f u)) (Icc 0 S) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuousOn_const.mul continuousOn_id).rexp.mul (hf.ham_continuous hb hu))
      (f' := fun u => Real.exp (d*u) * d * ham (f u)
        + Real.exp (d*u) * (-2 * ν * hamLoss β (f u))) ?_ ?_
    · rw [interior_Icc]
      intro u hu'
      exact ((exp_slope (t := u) (d := d)).mul (hf.ham_deriv hb hu hu')).hasDerivWithinAt
    · rw [interior_Icc]
      intro u hu'
      have hum := Ioo_subset_Icc_self hu'
      have h := Rayleigh.hamLoss_bound (hf.datum_at hum) hb hu hp
        (hf.mass_le_rayleigh_mul_ham hb hu hn hne hum)
      dsimp only [d]
      linarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ 2 * ν * Real.exp (2 * ν * rayleigh a ^ β * u) by positivity)]
  have h := hmono (left_mem_Icc.mpr hf.pos.le) ht ht.1
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  simpa only [mul_zero, Real.exp_zero, one_mul, hf.initial] using h

theorem Solves.ham_pos (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hne : a ≠ 0) (ht : t ∈ Icc 0 S) : 0 < ham (f t) := by
  have ha := hf.datum_at (left_mem_Icc.mpr hf.pos.le)
  rw [hf.initial] at ha
  exact (mul_pos (Real.exp_pos _) (Rayleigh.ham_pos ha hne)).trans_le
    (hf.ham_lower hb hu hn hne ht)

theorem Solves.rayleigh_antitone (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hne : a ≠ 0) : AntitoneOn (fun u => rayleigh (f u)) (Icc 0 S) := by
  intro s hs t ht hst
  have hp := hf.ham_pos hb hu hn hne hs
  have hC : 0 ≤ rayleigh (f s) := div_nonneg
    (hp.le.trans (Rayleigh.ham_le_mass (hf.rapid.atTime hs))) hp.le
  exact (div_le_iff₀ (hf.ham_pos hb hu hn hne ht)).mpr
    (hf.rayleigh_barrier hb hu hn hC hs ht hst (Rayleigh.quotient_mul (hf.datum_at hs)).ge)

theorem Solves.lowMass_lower (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hne : a ≠ 0) (ht : t ∈ Icc 0 S) :
    Real.exp (-(2 * ν * rayleigh a ^ β * t)) * ham a ≤ 2 * lowMass (2 * rayleigh a) (f t) := by
  have ha := hf.datum_at (left_mem_Icc.mpr hf.pos.le)
  rw [hf.initial] at ha
  have hp := zero_lt_one.trans_le (Rayleigh.one_le ha hne)
  have h := Rayleigh.low_retention (hf.rapid.atTime ht) (show 0 < 2 * rayleigh a by positivity)
  have hlow : 0 ≤ lowMass (2 * rayleigh a) (f t) :=
    tsum_nonneg (fun _ => by split <;> positivity)
  apply (hf.ham_lower hb hu hn hne ht).trans
  apply le_of_mul_le_mul_left _ hp
  linarith only [h, hlow, hf.mass_le_rayleigh_mul_ham hb hu hn hne ht]

/-- Equality between two distinct times forces one-circle support throughout
the whole interval, including both endpoints. -/
theorem Solves.rayleigh_rigidity (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hne : a ≠ 0) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hst : s < t) (he : rayleigh (f s) = rayleigh (f t)) :
    ∀ r ∈ Icc s t, OnCircle (rayleigh (f s)) (f r) := by
  let C := rayleigh (f s)
  have hC : 0 ≤ C := by
    have hp := hf.ham_pos hb hu hn hne hs
    exact div_nonneg (hp.le.trans (Rayleigh.ham_le_mass (hf.rapid.atTime hs))) hp.le
  have hi : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs.1 ht.2
  have gap : EqOn (weightedGap β ν C f) (fun _ => 0) (Icc s t) := by
    intro r hr
    have hanti := hf.weightedGap_antitone hb hu hn hC
    have hgs : weightedGap β ν C f s = 0 := by
      simp only [weightedGap, C, Rayleigh.quotient_mul (hf.datum_at hs), sub_self, mul_zero]
    have hgt : weightedGap β ν C f t = 0 := by
      simp only [weightedGap, C, he, Rayleigh.quotient_mul (hf.datum_at ht), sub_self, mul_zero]
    exact le_antisymm ((hanti hs (hi hr) hr.1).trans hgs.le)
      (hgt.ge.trans (hanti (hi hr) ht hr.2))
  have hsing : ∀ r ∈ Ioo s t, OnCircle C (f r) := by
    intro r hr
    have hr' : r ∈ Ioo 0 S := ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
    have hd : HasDerivAt (weightedGap β ν C f) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (gap.eventuallyEq_of_mem (Icc_mem_nhds hr.1 hr.2))
    have hd' := (hf.weightedGap_deriv hb hu C hr').unique hd
    have hexp : -(2 * ν * Real.exp (2 * ν * C ^ β * r)) ≠ 0 := by
      exact neg_ne_zero.mpr (by positivity)
    exact (Rayleigh.dispersion_eq_iff (hf.datum_at (Ioo_subset_Icc_self hr')) hb hu hC).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp hd').resolve_left hexp))
  intro r hr k hk
  by_contra hnk
  have hzero : EqOn (fun u => f u k) (fun _ => 0) (Ioo s t) := by
    intro u hu'
    by_contra hneq
    exact hnk (hsing u hu' k hneq)
  have hcont : ContinuousOn (fun u => f u k) (Icc s t) := by
    intro u hu'
    obtain ⟨_,_,hd⟩ := hf.equation u (hi hu') k
    exact hd.continuousWithinAt.mono hi
  exact hk (hzero.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hst.ne]) hr)

end DSQG
