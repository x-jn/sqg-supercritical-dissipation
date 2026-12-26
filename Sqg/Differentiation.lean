/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Rapid decay of the SQG vector field and differentiation of the energies

The convolution is controlled by a summable majorant on pairs of modes.
The derivative of a polynomially weighted energy is dominated by an
absolutely summable sequence independent of time on the closed interval.
-/

@[expose] public section
noncomputable section
namespace DSQG

/-- A nonnegative majorant even for a possibly empty time interval. -/
private theorem UniformRapid.majorant {f : History} {S : ℝ} (hf : UniformRapid f S)
    (m : ℕ) : ∃ b : Mode → ℝ, Summable b ∧ 0 ≤ b ∧
      ∀ t ∈ Set.Icc 0 S, ∀ k, weight m k * ‖f t k‖ ≤ b k := by
  obtain ⟨b, hb, h⟩ := hf m
  exact ⟨_, hb.abs, fun k => abs_nonneg _, fun t ht k => (h t ht k).trans (le_abs_self _)⟩

/-- A spatial derivative is charged only to the second argument. -/
theorem weight_interaction_le (a b : Field) (m : ℕ) (k p : Mode) :
    weight m k * ‖interaction a b k p‖ ≤
      (weight m p * ‖a p‖) * (weight (m+1) (k-p) * ‖b (k-p)‖) := by
  have hw : weight m k ≤ weight m p * weight m (k-p) := by
    simpa only [add_sub_cancel] using weight_add_le m p (k-p)
  have hq : weight m (k-p) * radius (k-p) ≤ weight (m+1) (k-p) := by
    rw [weight, weight, pow_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (weight_nonneg _ _)
  calc
    _ ≤ (weight m p * weight m (k-p)) * (‖a p‖ * (radius (k-p) * ‖b (k-p)‖)) :=
      mul_le_mul hw (norm_interaction_le _ _ _ _) (norm_nonneg _)
        (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
    _ = (weight m p * ‖a p‖) * (weight m (k-p) * radius (k-p) * ‖b (k-p)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
      (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))

/-- The bilinear transport term preserves uniform rapid decay. -/
theorem UniformRapid.adv {f g : History} {S : ℝ} (hf : UniformRapid f S)
    (hg : UniformRapid g S) : UniformRapid (fun t => DSQG.adv (f t) (g t)) S := by
  intro m
  obtain ⟨u, hu, hu₀, hfu⟩ := hf.majorant m
  obtain ⟨v, hv, hv₀, hgv⟩ := hg.majorant (m+1)
  have hi : Function.Injective (fun z : Mode × Mode => (z.2, z.1 - z.2)) := by
    rintro ⟨k, p⟩ ⟨l, q⟩ h
    change (p, k - p) = (q, l - q) at h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_inj.mp h) rfl
  have hs : Summable (fun z : Mode × Mode => u z.2 * v (z.1 - z.2)) :=
    (hu.mul_of_nonneg hv hu₀ hv₀).comp_injective hi
  refine ⟨_, hs.prod, ?_⟩
  intro t ht k
  have hnorm := ((hf.atTime ht).summable_interaction (hg.atTime ht) k).norm
  calc
    _ ≤ weight m k * ∑' p, ‖interaction (f t) (g t) k p‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) (weight_nonneg _ _)
    _ = ∑' p, weight m k * ‖interaction (f t) (g t) k p‖ := (hnorm.tsum_mul_left _).symm
    _ ≤ _ := (hnorm.mul_left _).tsum_le_tsum (fun p =>
      (weight_interaction_le _ _ _ _ _).trans
        (mul_le_mul (hfu t ht p) (hgv t ht (k-p))
          (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) (hu₀ p))) (hs.prod_factor k)

private theorem radius_power_envelope {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) (k : Mode) :
    radius k ^ β ≤ 1 + radius k := by
  calc
    _ ≤ (1 + radius k) ^ β := Real.rpow_le_rpow (radius_nonneg _)
      (le_add_of_nonneg_left zero_le_one) hb.le
    _ ≤ (1 + radius k) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (radius_nonneg _)) hu
    _ = _ := Real.rpow_one _

/-- Uniform decay of the dissipative vector field on the closed interval.
The coefficient can have either sign for this summability assertion. -/
theorem UniformRapid.rhs {f : History} {S β : ℝ} (hf : UniformRapid f S)
    (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ) :
    UniformRapid (fun t => DSQG.rhs β ν (f t)) S := by
  intro m
  obtain ⟨u, hu', _, hfu⟩ := (hf.adv hf).majorant m
  obtain ⟨v, hv, _, hfv⟩ := hf.majorant (m+1)
  refine ⟨fun k => u k + |ν| * v k, hu'.add (hv.mul_left _), ?_⟩
  intro t ht k
  have hpow := radius_power_envelope hb hu k
  unfold DSQG.rhs
  calc
    _ ≤ weight m k * (‖DSQG.adv (f t) (f t) k‖ +
        ‖(decayRate β ν k : ℂ) * f t k‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_nonneg _ _)
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add (hfu t ht k) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, decayRate, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) β)]
      calc
        _ ≤ weight m k * (|ν| * (1 + radius k) * ‖f t k‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
              (norm_nonneg _)) (weight_nonneg _ _)
        _ = |ν| * (weight (m+1) k * ‖f t k‖) := by unfold weight; rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hfv t ht k) (abs_nonneg _)

private theorem realInner_pair (x y : ℂ) : inner ℝ x y = pair x y := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

/-- A majorant for the mixed energy summand. -/
theorem UniformRapid.pair_majorant {f g : History} {S : ℝ} (hf : UniformRapid f S)
    (hg : UniformRapid g S) {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) :
    ∃ b : Mode → ℝ, Summable b ∧
      ∀ t ∈ Set.Icc 0 S, ∀ k, ‖w k * pair (f t k) (g t k)‖ ≤ b k := by
  obtain ⟨u, hu, hu₀, hfu⟩ := hf.majorant m
  obtain ⟨v, hv, hv₀, hgv⟩ := hg.majorant 0
  have hi : Function.Injective (fun k : Mode => (k, k)) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨fun k => u k * v k, (hu.mul_of_nonneg hv hu₀ hv₀).comp_injective hi, ?_⟩
  intro t ht k
  have hp : |pair (f t k) (g t k)| ≤ ‖f t k‖ * ‖g t k‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  have hgk : ‖g t k‖ ≤ v k := by simpa [weight] using hgv t ht k
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ weight m k * (‖f t k‖ * ‖g t k‖) :=
      mul_le_mul (hw k) hp (abs_nonneg _) (weight_nonneg _ _)
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul (hfu t ht k) hgk (norm_nonneg _) (hu₀ k)

theorem UniformRapid.energy_majorant {f : History} {S : ℝ} (hf : UniformRapid f S)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) :
    ∃ b : Mode → ℝ, Summable b ∧
      ∀ t ∈ Set.Icc 0 S, ∀ k, ‖w k * ‖f t k‖^2‖ ≤ b k := by
  simpa only [← realInner_pair, real_inner_self_eq_norm_sq] using hf.pair_majorant hf hw

theorem energy_continuousOn_of_weight {f g : History} {S : ℝ} (hf : UniformRapid f S)
    (_hg : UniformRapid g S)
    (hd : ∀ s ∈ Set.Icc 0 S, ∀ k,
      HasDerivWithinAt (fun r => f r k) (g s k) (Set.Icc 0 S) s)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) :
    ContinuousOn (fun s => energy w (f s)) (Set.Icc 0 S) := by
  obtain ⟨u, hu, h⟩ := hf.energy_majorant hw
  refine continuousOn_tsum (f := fun k s => w k * ‖f s k‖^2) ?_ hu (fun k s hs => h s hs k)
  intro k
  have hc : ContinuousOn (fun s => f s k) (Set.Icc 0 S) :=
    fun s hs => (hd s hs k).continuousWithinAt
  exact continuousOn_const.mul (hc.norm.pow 2)

theorem energy_continuousOn {f g : History} {S : ℝ} (hf : UniformRapid f S)
    (hg : UniformRapid g S)
    (hd : ∀ s ∈ Set.Icc 0 S, ∀ k,
      HasDerivWithinAt (fun r => f r k) (g s k) (Set.Icc 0 S) s)
    {w : Mode → ℝ} (hw : ∀ k, |w k| ≤ 1) :
    ContinuousOn (fun s => energy w (f s)) (Set.Icc 0 S) :=
  energy_continuousOn_of_weight hf hg hd (m := 0) (by simpa [weight] using hw)

theorem energy_deriv_of_weight {f g : History} {S t : ℝ} (hf : UniformRapid f S)
    (hg : UniformRapid g S)
    (hd : ∀ s ∈ Set.Icc 0 S, ∀ k,
      HasDerivWithinAt (fun r => f r k) (g s k) (Set.Icc 0 S) s)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => energy w (f s)) (2 * ∑' k, w k * pair (f t k) (g t k)) t := by
  obtain ⟨u, hu, h⟩ := hf.pair_majorant hg hw
  obtain ⟨v, hv, h'⟩ := hf.energy_majorant hw
  have hsum : Summable (fun k => w k * ‖f t k‖^2) :=
    hv.of_norm_bounded (h' t (Set.Ioo_subset_Icc_self ht))
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k s => w k * ‖f s k‖^2)
    (g' := fun k s => 2 * (w k * pair (f s k) (g s k)))
    (hu.mul_left 2) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ht hsum ht
  · intro k s hs
    have hd' := (hd s (Set.Ioo_subset_Icc_self hs) k).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    simpa only [realInner_pair, mul_left_comm (w k) (2 : ℝ)] using
      hd'.norm_sq.const_mul (w k)
  · intro k s hs
    rw [norm_mul, Real.norm_eq_abs (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (h s (Set.Ioo_subset_Icc_self hs) k) (by norm_num)

theorem energy_deriv {f g : History} {S t : ℝ} (hf : UniformRapid f S)
    (hg : UniformRapid g S)
    (hd : ∀ s ∈ Set.Icc 0 S, ∀ k,
      HasDerivWithinAt (fun r => f r k) (g s k) (Set.Icc 0 S) s)
    {w : Mode → ℝ} (hw : ∀ k, |w k| ≤ 1) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => energy w (f s)) (2 * ∑' k, w k * pair (f t k) (g t k)) t :=
  energy_deriv_of_weight hf hg hd (m := 0) (by simpa [weight] using hw) ht

private theorem pair_damped_sub (x y : ℂ) (r : ℝ) :
    pair x (y - (r : ℂ) * x) = pair x y - r * ‖x‖^2 := by
  have h : pair x x = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_eq_re_inner ℂ, RCLike.inner_apply']
    rfl
  rw [← h]
  unfold pair
  rw [mul_sub, Complex.sub_re, mul_left_comm (star x) (r : ℂ) x, Complex.re_ofReal_mul]

private theorem Solves.deriv_modes_for_rate {β ν S : ℝ} {a : Field} {f : History}
    (hs : Solves β ν a f S) (s : ℝ) (hs' : s ∈ Set.Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun r => f r k) (rhs β ν (f s) k) (Set.Icc 0 S) s := by
  obtain ⟨z, hz, hder⟩ := hs.equation s hs' k
  rwa [rhs, adv, hz.tsum_eq]

/-- The balance law for real weights bounded in modulus by (1 + |k|)^m.
The two sums in the rate are evaluated only after establishing convergence separately. -/
theorem Solves.spectral_energy_rate {β ν S t : ℝ} {a : Field} {f : History}
    (hs : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    {w : Mode → ℝ} {m : ℕ} (hw : ∀ k, |w k| ≤ weight m k) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => energy w (f s))
      (2 * ((∑' k, w k * pair (f t k) (adv (f t) (f t) k)) -
        ν * energy (fun k => w k * radius k ^ β) (f t))) t := by
  have hd := energy_deriv_of_weight hs.rapid (hs.rapid.rhs hb hu ν) hs.deriv_modes_for_rate hw ht
  obtain ⟨u, h₁, h₂⟩ := hs.rapid.pair_majorant (hs.rapid.adv hs.rapid) hw
  have ht' := Set.Ioo_subset_Icc_self ht
  have ha : Summable (fun k => w k * pair (f t k) (adv (f t) (f t) k)) :=
    h₁.of_norm_bounded (h₂ t ht')
  have hw' : ∀ k, |w k * radius k ^ β| ≤ weight (m+1) k := by
    intro k
    have hpow := radius_power_envelope hb hu k
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (radius_nonneg k) β), weight, pow_succ]
    exact mul_le_mul (hw k) hpow (Real.rpow_nonneg (radius_nonneg _) _) (weight_nonneg _ _)
  obtain ⟨v, h₃, h₄⟩ := hs.rapid.energy_majorant (w := fun k => w k * radius k ^ β) hw'
  have hν : Summable (fun k => (w k * radius k ^ β) * ‖f t k‖^2) :=
    h₃.of_norm_bounded (h₄ t ht')
  rw [energy, ← hν.tsum_mul_left ν, ← ha.tsum_sub (hν.mul_left ν)]
  convert hd using 2
  apply tsum_congr
  intro k
  simp only [rhs, pair_damped_sub, decayRate]
  ring

/-- Every integer-order Sobolev energy is continuous up to the time endpoints. -/
theorem Solves.sob_continuousOn_of_modes {β ν S : ℝ} {a : Field} {f : History}
    (hs : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (m : ℕ) :
    ContinuousOn (fun s => sob m (f s)) (Set.Icc 0 S) := by
  apply energy_continuousOn_of_weight hs.rapid (hs.rapid.rhs hb hu ν)
    hs.deriv_modes_for_rate (w := fun k => weight m k ^ 2) (m := m*2)
  intro k
  rw [abs_of_nonneg (sq_nonneg _), weight, weight, pow_mul]

theorem Solves.sob_rate_formula {β ν S t : ℝ} {a : Field} {f : History}
    (hs : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (m : ℕ) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => sob m (f s))
      (2 * ((∑' k, weight m k ^ 2 * pair (f t k) (adv (f t) (f t) k)) -
        ν * energy (fun k => weight m k ^ 2 * radius k ^ β) (f t))) t := by
  apply hs.spectral_energy_rate hb hu (w := fun k => weight m k ^ 2) (m := m*2) _ ht
  intro k
  rw [abs_of_nonneg (sq_nonneg _), weight, weight, pow_mul]

end DSQG
