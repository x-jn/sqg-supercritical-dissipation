/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fourier
public import Sqg.Balances

/-!
# Physical derivative energies

The sum of the two pure order-m derivative energies controls the full
inhomogeneous Sobolev energy for zero mean data. The estimate involves
only integrals of the physical derivatives and has no low-frequency error.
-/

@[expose] public section
noncomputable section
namespace DSQG

/-- Repeated differentiation in a fixed direction. -/
def directionalPower (v : Point) (m : ℕ) (u : Point → ℝ) : Point → ℝ :=
  (fun f : Point → ℝ => fun x : Point => fderiv ℝ f x v)^[m] u

def derivativeEnergy (m : ℕ) (u : Point → ℝ) : ℝ :=
  cellMean (fun x => directionalPower (1,0) m u x ^ 2) +
  cellMean (fun x => directionalPower (0,1) m u x ^ 2)

variable {a : Field} {u : Point → ℝ}

private theorem power_formula (ha : Datum a) (v : Point) (D : Field → Field)
    (ρ : Mode → ℝ) (hD : ∀ {b}, Datum b → Datum (D b))
    (hc : ∀ {b}, Datum b → ∀ x, fderiv ℝ (scalar b) x v = scalar (D b) x)
    (hρ : ∀ b k, ‖D b k‖ = ρ k * ‖b k‖) (m : ℕ) :
    ∃ b, Datum b ∧ directionalPower v m (scalar a) = scalar b ∧
      ∀ k, ‖b k‖ = ρ k ^ m * ‖a k‖ := by
  induction m with
  | zero => exact ⟨a,ha,rfl,fun k => by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,he,hn⟩ := ih
    refine ⟨D b,hD hb,?_,fun k => ?_⟩
    · unfold directionalPower at he ⊢
      rw [Function.iterate_succ_apply', he]
      exact funext (hc hb)
    · rw [hρ,hn,pow_succ']
      ring

theorem Datum.pure_derivatives (ha : Datum a) (m : ℕ) :
    ∃ b c, Datum b ∧ Datum c ∧
      derivativeEnergy m (scalar a) = mass b + mass c ∧
      (∀ k, ‖b k‖ = |(k.1 : ℝ)| ^ m * ‖a k‖) ∧
      (∀ k, ‖c k‖ = |(k.2 : ℝ)| ^ m * ‖a k‖) := by
  obtain ⟨b,hb,eb,nb⟩ := power_formula ha (1,0) DSQG.dx (fun k => |(k.1 : ℝ)|)
    (fun h => h.dx)
    (fun h x => by simpa only [mul_one,mul_zero,add_zero] using h.2.fderiv_scalar x (1,0))
    (fun a k => by rw [DSQG.dx,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]) m
  obtain ⟨c,hc,ec,nc⟩ := power_formula ha (0,1) DSQG.dy (fun k => |(k.2 : ℝ)|)
    (fun h => h.dy)
    (fun h x => by simpa only [mul_one,mul_zero,zero_add] using h.2.fderiv_scalar x (0,1))
    (fun a k => by rw [DSQG.dy,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]) m
  exact ⟨b,c,hb,hc,by rw [derivativeEnergy,eb,ec,hb.parseval,hc.parseval],nb,nc⟩

theorem Datum.sob_le_derivativeEnergy (ha : Datum a) (m : ℕ) :
    sob m a ≤ ((4 : ℝ)^m)^2 * derivativeEnergy m (scalar a) := by
  obtain ⟨b,c,hb,hc,he,nb,nc⟩ := ha.pure_derivatives m
  have hm : ∀ k : Mode, |(1 : ℝ)| ≤ weight 0 k := by simp [weight]
  have hsb := hb.2.energy_series hm
  have hsc := hc.2.energy_series hm
  have hsa := ha.2.energy_series (w := fun k => weight m k ^ 2) (m := m*2)
    (fun k => by rw [abs_of_nonneg (sq_nonneg _), weight, weight, pow_mul])
  rw [he,sob,mass,mass,energy,energy,energy,← hsb.tsum_add hsc,← tsum_mul_left]
  refine hsa.tsum_le_tsum (fun k => ?_) ((hsb.add hsc).mul_left _)
  simp only [one_mul,nb,nc]
  by_cases hk : k = 0
  · simp [hk,ha.1.1]
  have hr : radius k ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    rw [radius, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq,sq_abs,sq_abs]
    linarith only [show 0 ≤ 2 * |(k.1 : ℝ)| * |(k.2 : ℝ)| by positivity]
  have hbnd {x : ℝ} (hx : 1 + radius k ≤ 4 * x) :
      weight m k ^ 2 * ‖a k‖ ^ 2 ≤ ((4 : ℝ)^m)^2 * (x ^ m * ‖a k‖) ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← mul_assoc, ← mul_pow]
    have hh := add_nonneg zero_le_one (radius_nonneg k)
    exact pow_le_pow_left₀ (mul_nonneg (weight_nonneg m k) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hx m) (norm_nonneg _)) _
  rcases le_total |(k.1 : ℝ)| |(k.2 : ℝ)| with h | h
  · exact (hbnd (x := |(k.2 : ℝ)|) (by linarith only [hr,one_le_radius hk,h])).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
  · exact (hbnd (x := |(k.1 : ℝ)|) (by linarith only [hr,one_le_radius hk,h])).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))

theorem SmoothDatum.sob_le_derivativeEnergy (hu : SmoothDatum u) (m : ℕ) :
    sob m (coeff u) ≤ ((4 : ℝ)^m)^2 * derivativeEnergy m u := by
  simpa only [hu.scalar_coeff] using hu.toDatum.sob_le_derivativeEnergy m

end DSQG
