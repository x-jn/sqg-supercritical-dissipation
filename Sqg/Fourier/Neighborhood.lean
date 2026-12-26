/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier.Basin

/-!
# A physical neighbourhood of every unit Helmholtz datum

The fifth-derivative energy of the perturbation has an arbitrary fixed
upper bound. Only its variance must be sufficiently small, with a radius
that may depend on this bound, the reference datum and the equation.
-/

@[expose] public section
noncomputable section
namespace DSQG

variable {u v : Point → ℝ} {β ν : ℝ}

private theorem energy_sub_le (hu : SmoothDatum u) (hv : SmoothDatum v)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) (hp : ∀ k, 0 ≤ w k) :
    energy w (coeff u) ≤ 2 * (energy w (coeff v) + energy w (coeff (fun x => u x - v x))) := by
  have ha := hu.toDatum.2.energy_series hw
  have hb := hv.toDatum.2.energy_series hw
  have hc := (hu.sub hv).toDatum.2.energy_series hw
  rw [energy,energy,energy,← hb.tsum_add hc,← tsum_mul_left]
  refine ha.tsum_le_tsum (fun k => ?_) ((hb.add hc).mul_left _)
  rw [coeff_sub hu.smooth.continuous hv.smooth.continuous,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hp k)
  have hh : ‖coeff u k‖ ≤ ‖coeff v k‖ + ‖coeff u k - coeff v k‖ := by
    simpa only [add_sub_cancel] using norm_add_le (coeff v k) (coeff u k - coeff v k)
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    (by nlinarith only [sq_nonneg (‖coeff v k‖ - ‖coeff u k - coeff v k‖)])

theorem SmoothDatum.classical_neighborhood (hv : SmoothDatum v) (he : UnitHelmholtz v)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, SmoothDatum u →
      variance (fun x => u x - v x) ≤ ε^2 →
      derivativeEnergy 5 (fun x => u x - v x) ≤ M →
      ∃ θ, ClassicalGlobal β ν u θ := by
  let A := |variance v| + |derivativeEnergy 5 v| + |M| + 10
  have hA : 10 ≤ A := by
    unfold A
    linarith only [abs_nonneg (variance v),abs_nonneg (derivativeEnergy 5 v),abs_nonneg M]
  have hA' : 0 < A := by linarith
  have hvA : variance v + 1 ≤ A := by
    unfold A
    linarith only [le_abs_self (variance v),abs_nonneg (derivativeEnergy 5 v),abs_nonneg M]
  have hdA : derivativeEnergy 5 v + M ≤ A := by
    unfold A
    linarith only [abs_nonneg (variance v),le_abs_self (derivativeEnergy 5 v),le_abs_self M]
  let N := max 2 ((2^24 * A / ν) ^ β⁻¹)
  have hN : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hs : 2^24 * A ≤ ν * N^β := by
    rw [mul_comm ν, ← div_le_iff₀ hn]
    have h : 0 ≤ 2^24 * A / ν := by positivity
    exact (Real.rpow_inv_rpow h hb.ne').symm.le.trans
      (Real.rpow_le_rpow (Real.rpow_nonneg h _) (le_max_right _ _) hb.le)
  refine ⟨(N^2)⁻¹, by positivity, fun u hf hm hd => ?_⟩
  have hν : N^4 * variance (fun x => u x - v x) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ N^4)).trans_eq ?_
    field_simp
  have hm' := hm.trans (show ((N^2)⁻¹)^2 ≤ 1 by
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hN1)))
  have hi : InBasin β ν N A (coeff u) := by
    refine ⟨hN1,hA',hs,?_,?_,?_⟩
    · have h := energy_sub_le hf hv (w := fun _ => 1) (m := 0)
        (by simp [weight]) (fun _ => zero_le_one)
      change mass (coeff u) ≤ 2 * (mass (coeff v) + mass (coeff (fun x => u x - v x))) at h
      rw [← hv.parseval, ← (hf.sub hv).parseval] at h
      unfold variance at hm' hvA
      nlinarith only [h,hvA,hm',hA]
    · refine (mul_le_mul_of_nonneg_left (hf.excess_le_distance hv he)
        (by positivity : 0 ≤ N^4)).trans (hν.trans ?_)
      nlinarith only [hA]
    · have h := energy_sub_le hf hv (w := fun k => weight 5 k ^ 2)
        (weight_square 5) (fun _ => sq_nonneg _)
      change sob 5 (coeff u) ≤ 2 * (sob 5 (coeff v) + sob 5 (coeff (fun x => u x - v x))) at h
      have h1 := hv.sob_le_derivativeEnergy 5
      have h2 := (hf.sub hv).sob_le_derivativeEnergy 5
      have h3 : (512 * 2^3 * A)^2 ≤ (512 * N^3 * A)^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hN 3) (by norm_num)) hA'.le) 2
      refine lt_of_lt_of_le ?_ h3
      nlinarith only [h,h1,h2,hd,hdA,hA]
  obtain ⟨f,hf',_⟩ := global_of_basin hb hu hn hf.toDatum hi
  have hθ := hf'.toClassical hf.toDatum hb hu
  rw [hf.scalar_coeff] at hθ
  exact ⟨_,hθ⟩

end DSQG
