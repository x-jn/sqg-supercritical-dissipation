/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Synthesis.Linear
public import Sqg.Examples

/-!
# Large solutions with mode transfer outside every bottom-shell basin

A large second harmonic is perturbed by a first harmonic. The excess is
too large for any choice of parameters in the bottom-shell condition,
but the reference on the second shell allows a nonempty interval of
perturbations. The mixed mode is genuinely generated.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Filter Topology

variable {β ν G H B d : ℝ} {a : Field}

/-- At any fixed finite Sobolev bound there is a positive squared L²
radius on which the perturbation theorem applies uniformly. -/
theorem Decays.neighborhood (ha : Decays β ν G H a)
    (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hG : 0 ≤ G) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ ε P Q : ℝ, 0 < ε ∧ 0 < P ∧ 0 < Q ∧
      ∀ b, Datum b → sob 5 b ≤ B^2 → mass (b-a) ≤ ε → Decays β ν P Q b := by
  let L := G+H+B+1
  have hL : 0 < L := by dsimp [L]; positivity
  let R := max 1 (((2^24*L + 3*ν)/ν)^β⁻¹)
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 := zero_lt_one.trans_le hR
  have hs : 2^24*L + 3*ν ≤ ν*R^β := by
    rw [mul_comm ν, ← div_le_iff₀ hn]
    have h := Real.rpow_le_rpow (by positivity)
      (le_max_right (1 : ℝ) (((2^24*L + 3*ν)/ν)^β⁻¹)) hβ.le
    rw [Real.rpow_inv_rpow (by positivity) hβ.ne'] at h
    exact h
  have hl : L ≤ R^3*L := le_mul_of_one_le_left hL.le (one_le_pow₀ hR)
  have hGL : G ≤ L := by dsimp [L]; linarith
  have hHL : H ≤ R^3*L := le_trans (by dsimp [L]; linarith : H ≤ L) hl
  have hBL : B < 256*R^3*L := by
    have h : B < L := by dsimp [L]; linarith
    linarith only [h, hl, hL]
  refine ⟨L^2/(R^4*Real.exp (2*G/ν)), 32897*L, 256*R^3*L, by positivity,
    by positivity, by positivity, fun b hb hb' hd => ?_⟩
  refine ha.perturb hb hβ hu hn hR hL hs hG hH hGL hHL ?_
    (hb'.trans_lt (pow_lt_pow_left₀ hBL hB (by decide)))
  exact (show R^4 * mass (b-a) * Real.exp (2*G/ν) =
    mass (b-a)*(R^4*Real.exp (2*G/ν)) by ring).le.trans ((le_div_iff₀ (by positivity)).mp hd)

namespace TwoWaves

private theorem vertical (d : ℝ) : NoTransfer (twoWaves 0 d) := by
  have h : ∀ k, twoWaves 0 d k ≠ 0 → k.1 = 0 := by
    intro k hk
    by_contra hne
    exact hk (by simp [twoWaves,crossWaves,hne])
  exact fun p q hp hq => Or.inl (by simp [wedge,h p hp,h q hq])

private theorem mass_diff (m d : ℝ) :
    mass (twoWaves m d - twoWaves 0 d) = 2*m^2 := by
  have h : twoWaves m d - twoWaves 0 d = twoWaves m 0 := by
    funext k
    simp only [twoWaves,Pi.sub_apply,crossWaves]
    split_ifs <;> simp
  rw [h, twoWaves, CrossWaves.mass_eq m 0 le_rfl]
  ring

theorem outside_every_basin (hu : β ≤ 1) (hn : 0 < ν) (hd : ν ≤ d)
    (m N A : ℝ) : ¬ InBasin β ν N A (twoWaves m d) := by
  rintro ⟨hN,hA,hsmall,_,he,_⟩
  rw [twoWaves, CrossWaves.excess_eq m d le_rfl] at he
  norm_num at he
  have hN' := zero_lt_one.trans_le hN
  have hr : N^β ≤ N := (Real.rpow_le_rpow_of_exponent_le hN hu).trans_eq (Real.rpow_one _)
  have h1 := hsmall.trans (mul_le_mul_of_nonneg_left hr hn.le)
  have h2 : ν*N ≤ N^2*d := by
    refine (mul_le_mul_of_nonneg_right hd hN'.le).trans ?_
    rw [mul_comm d, sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN'.le hN) (hn.le.trans hd)
  have h3 : A < N^2*d := by linarith only [hA,h1,h2]
  have h4 := pow_lt_pow_left₀ h3 hA.le (by decide : (2 : ℕ) ≠ 0)
  linarith only [he,h4]

/-- For every d ≥ ν, a whole interval of positive first harmonics gives
genuine mode transfer, global smoothness and exponential decay, while
violating the first basin criterion at every comparison scale. -/
theorem global_outside_basin (hβ : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hd : ν ≤ d) :
    ∃ δ P Q : ℝ, 0 < δ ∧ 0 < P ∧ 0 < Q ∧ ∀ m, 0 < m → m ≤ δ →
      Datum (twoWaves m d) ∧ (∀ N A, ¬ InBasin β ν N A (twoWaves m d)) ∧
      Decays β ν P Q (twoWaves m d) ∧ twoWaves m d (1,2) = 0 ∧
      ∃ f, Global β ν (twoWaves m d) f ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f t (1,2) ≠ 0 := by
  have hdp := hn.trans_le hd
  have ha := CrossWaves.datum 0 d (n := 2) le_rfl
  have h := (vertical d).decays ha hβ hu hn
  obtain ⟨ε,P,Q,hε,hP,hQ,hnear⟩ := h.neighborhood hβ hu hn
    (tsum_nonneg fun k => mul_nonneg (weight_nonneg 1 k) (norm_nonneg _))
    (Real.sqrt_nonneg _) (by positivity : 0 ≤ 512*(1+d))
  refine ⟨min 1 (Real.sqrt (ε/2)),P,Q,by positivity,hP,hQ,fun m hm hm' => ?_⟩
  obtain ⟨hm1,hm2⟩ := le_min_iff.mp hm'
  have hb := CrossWaves.datum m d (n := 2) le_rfl
  have hs : sob 5 (twoWaves m d) ≤ (512*(1+d))^2 := by
    rw [twoWaves,CrossWaves.sob_eq m d le_rfl]
    norm_num
    linarith only [pow_le_pow_left₀ hm.le hm1 2, hdp, sq_nonneg d]
  have he : mass (twoWaves m d - twoWaves 0 d) ≤ ε := by
    rw [mass_diff]
    have he' := pow_le_pow_left₀ hm.le hm2 2
    rw [Real.sq_sqrt (by positivity)] at he'
    linarith only [he']
  have hdec := hnear _ hb hs he
  refine ⟨hb,outside_every_basin hu hn hd m,hdec,CrossWaves.mixed m d le_rfl,?_⟩
  obtain ⟨f,hf,_⟩ := hdec
  refine ⟨f,hf,?_⟩
  have hpos : 0 < (((2 : ℤ) : ℝ)-1)*m*d := by norm_num; exact mul_pos hm hdp
  have hgt := CrossWaves.initial_growth le_rfl (hf 1 one_pos).1 hpos
  exact hgt.mono fun t ht => norm_pos_iff.mp (by simpa only [zero_mul] using ht)

end TwoWaves
end DSQG
