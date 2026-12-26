/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientTrace
public import Sqg.Rayleigh.Difference

/-!
# A mass gap forces a uniform loss in a final time window
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Set Rayleigh

variable {a b : Field} {f : History} {β ν M C L δ ε N D T R : ℝ}

private theorem split_mass (ha : Datum a) (hb : Datum b)
    (hβ : 0 < β) (hu : β ≤ 1) (hL : 0 < L) (hδ : 0 < δ) :
    δ * mass a ≤ (δ + δ^2) * mass b + (δ+1)*L*ham (a-b) + δ * (L^β)⁻¹ * massLoss β a := by
  refine hasSum_le ?_ ((mass_sum ha.2).mul_left δ)
    ((((mass_sum hb.2).mul_left (δ+δ^2)).add
      ((ham_sum (datum_sub ha hb).2).mul_left ((δ+1)*L))).add
      ((massLoss_sum ha.2 hβ hu).mul_left (δ*(L^β)⁻¹)))
  intro k
  have hr := radius_nonneg k
  have hp := Real.rpow_nonneg hr β
  have hq := Real.rpow_pos_of_pos hL β
  rcases le_total (radius k) L with h|h
  · by_cases hz : k = 0
    · subst k
      rw [ha.1.1,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    have hr' := zero_lt_one.trans_le (one_le_radius hz)
    have hh := (mul_le_mul_of_nonneg_left (le_abs_self (‖a k‖^2 - ‖b k‖^2)) hδ.le).trans
      (abs_sq_diff (a k) (b k) hδ)
    have h' := (one_le_inv_mul₀ hr').mpr h
    have h'' := mul_le_mul_of_nonneg_right h'
      (show 0 ≤ (δ+1)*‖a k-b k‖^2 by positivity)
    rw [Pi.sub_apply]
    linarith only [hh,h'',show 0 ≤ δ*(L^β)⁻¹ * (radius k ^ β * ‖a k‖^2) by positivity]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have h' := (one_le_inv_mul₀ hq).mpr (Real.rpow_le_rpow hL.le h hβ.le)
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ δ * ‖a k‖^2 by positivity)
    linarith only [h'']

/-- Fixing a positive mass gap and a Hamiltonian distance bound fixes a
positive lower bound on the dissipation, divided by the frequency power. -/
theorem gap_loss (hβ : 0 < β) (hu : β ≤ 1) (hM : 0 ≤ M) (hC : 0 < C) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℝ}, 0 < N → ∀ {a b : Field}, Datum a → Datum b →
      mass b ≤ M → M + ε ≤ mass a → N * ham (a-b) ≤ C → D * N^β ≤ massLoss β a := by
  let δ := ε/(4*(M+1))
  let η := δ*ε/(4*(δ+1)*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hη : 0 < η := by unfold η; positivity
  have h₁ : δ^2*M ≤ δ*ε/4 := by
    have he : δ * (4*(M+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he.le hδ.le,sq_nonneg δ]
  have h₂ : (δ+1)*η*C = δ*ε/4 := by unfold η; field_simp
  refine ⟨ε/2*η^β, by positivity, ?_⟩
  intro N hN a b ha hb hm hgap hh
  have hx := split_mass ha hb hβ hu (mul_pos hη hN) hδ
  have he : ε/2 ≤ ((η*N)^β)⁻¹ * massLoss β a := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [hx,h₁,h₂,mul_le_mul_of_nonneg_left hm (show 0 ≤ δ+δ^2 by positivity),
      mul_le_mul_of_nonneg_left hgap hδ.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (δ+1)*η by positivity)]
  rw [le_inv_mul_iff₀ (by positivity : 0 < (η*N)^β),Real.mul_rpow hη.le hN.le] at he
  exact (show ε/2*η^β*N^β = η^β*N^β*(ε/2) by ring).le.trans he

theorem window_drop (hf : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hR : 0 < R) (ht : 0 < T-R⁻¹)
    (hd : ∀ t ∈ Ioo 0 T, R*(T-t) ≤ 1 → D*R ≤ massLoss β (f t)) :
    mass (f (T-R⁻¹/2)) + ν*D ≤ mass (f (T-R⁻¹)) := by
  let u := T-R⁻¹
  let v := T-R⁻¹/2
  have hu' : 0 < u := ht
  have hi := inv_pos.mpr hR
  have huv : u < v := by unfold u v; linarith only [hi]
  have hvT : v < T := by unfold v; linarith only [hi]
  have h := hf v (hu'.trans huv) hvT
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun t => mass (f t))
    (fun t => -2 * ν * massLoss β (f t)) huv
    ((h.mass_continuous hβ hu).mono (Icc_subset_Icc_left hu'.le))
    (fun _ ht' => h.mass_deriv hβ hu ⟨hu'.trans ht'.1,ht'.2⟩)
  have hw : R*(T-s) ≤ 1 := by
    have hh : T-s ≤ R⁻¹ := by unfold u at hs; linarith only [hs.1]
    exact (mul_le_mul_of_nonneg_left hh hR.le).trans_eq (mul_inv_cancel₀ hR.ne')
  have hd' := hd s ⟨hu'.trans hs.1,hs.2.trans hvT⟩ hw
  have htime : R*(v-u) = 1/2 := by unfold u v; field_simp; ring
  have he' := (eq_div_iff (sub_pos.mpr huv).ne').mp he
  change mass (f v) + ν*D ≤ mass (f u)
  linarith only [he',congrArg (fun z => ν*D*z) htime,
    mul_le_mul_of_nonneg_left hd' (mul_pos hn (sub_pos.mpr huv)).le]

end DSQG.Cascade.Quotient
