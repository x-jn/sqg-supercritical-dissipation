/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Example
public import Sqg.Endpoint.Basic

/-!
# Separation of the critical criterion from the fifth-moment criterion

A fixed secondary mode keeps the excess bounded below. A third, remote
mode stays within the critical envelope while making the fifth moment
arbitrarily large. Thus no change of the two free parameters in the
earlier sufficient condition can cover this entire family.
-/
@[expose] public section
noncomputable section
namespace DSQG.Endpoint

variable {β ν B L m M H N A d : ℝ} {n p : ℤ} {a b : Field}

/-- A positive lower bound for the excess gives an upper bound for all
fifth moments allowed by the earlier sufficient condition. -/
theorem basin_sob_ceiling (hu : β ≤ 1) (hν : 0 < ν) (hi : InBasin β ν N A a)
    (hd : 0 < d) (he : d^2 ≤ excess a) :
    sob 5 a < (512 * ν * (ν/d)^4)^2 := by
  obtain ⟨hN,hA,hs,_,hc,ht⟩ := hi
  have hp := zero_lt_one.trans_le hN
  have ha : A ≤ ν * N := by
    have hx := (Real.rpow_le_rpow_of_exponent_le hN hu).trans_eq (Real.rpow_one N)
    linarith only [hs,hA,mul_le_mul_of_nonneg_left hx hν.le]
  have hda : N^2 * d ≤ A := by
    apply le_of_sq_le_sq _ hA.le
    rw [mul_pow, ← pow_mul, show (2:ℕ)*2 = 4 from rfl]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ N^4)).trans hc
  have hs' : N ≤ ν/d := by
    apply (le_div_iff₀ hd).mpr
    apply le_of_mul_le_mul_left _ hp
    linarith only [hda,ha]
  apply ht.trans_le
  apply pow_le_pow_left₀ (by positivity)
  calc
    512 * N^3 * A ≤ 512 * N^3 * (ν*N) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 512 * ν * N^4 := by ring
    _ ≤ 512 * ν * (ν/d)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs' 4) (by positivity)

namespace Waves

/-- The first wave carries the bottom shell and a fixed vertical mode.
The second wave contributes only the frequency pair (0,±p). -/
def triple (β B m : ℝ) (n p : ℤ) : Field :=
  wave β B m n + wave β B 0 p

private theorem remote_support {k : Mode} (h : wave β B 0 p k ≠ 0) :
    k.1 = 0 ∧ |k.2| = p := by
  by_contra he
  exact h (by simp [wave, crossWaves, he])

private theorem separate (β B m : ℝ) (h : n < p) (k : Mode) :
    wave β B m n k = 0 ∨ wave β B 0 p k = 0 := by
  by_cases hk : wave β B 0 p k = 0
  · exact .inr hk
  obtain ⟨hx,hy⟩ := remote_support hk
  exact .inl (by simp [wave, crossWaves, hx, hy, h.ne'])

theorem triple_datum (β B m : ℝ) (hn : 2 ≤ n) (h : n < p) :
    Datum (triple β B m n p) := by
  have ha := datum β B m hn
  have hb := datum β B 0 (hn.trans h.le)
  refine ⟨⟨?_,fun k => ?_⟩,fun j => ?_⟩
  · simp [triple,ha.1.1,hb.1.1]
  · simp [triple,ha.1.2,hb.1.2]
  · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg j k) (norm_nonneg _))
      (fun k => ?_) ((ha.2 j).add (hb.2 j))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg j k)

private theorem split_energy {w : Mode → ℝ} (h : ∀ k, a k = 0 ∨ b k = 0)
    (ha : Summable fun k => w k * ‖a k‖^2) (hb : Summable fun k => w k * ‖b k‖^2) :
    energy w (a+b) = energy w a + energy w b := by
  unfold energy
  rw [← ha.tsum_add hb]
  refine tsum_congr fun k => ?_
  rcases h k with hk | hk <;> simp [hk]

theorem energy_triple (β B m : ℝ) (hn : 2 ≤ n) (h : n < p)
    {w : Mode → ℝ} {j : ℕ} (hw : ∀ k, |w k| ≤ weight j k) :
    energy w (triple β B m n p) =
      energy w (wave β B m n) + energy w (wave β B 0 p) :=
  split_energy (separate β B m h) ((datum _ _ _ hn).2.energy_series hw)
    ((datum _ _ _ (hn.trans h.le)).2.energy_series hw)

theorem mass_triple (β B m : ℝ) (hn : 2 ≤ n) (h : n < p) :
    mass (triple β B m n p) = mass (wave β B m n) + mass (wave β B 0 p) :=
  energy_triple β B m hn h (w := fun _ => 1) (j := 0) (by simp [weight])

theorem sob_triple (β B m : ℝ) (hn : 2 ≤ n) (h : n < p) :
    sob 5 (triple β B m n p) = sob 5 (wave β B m n) + sob 5 (wave β B 0 p) :=
  energy_triple β B m hn h (weight_square 5)

theorem excess_triple (β B m : ℝ) (hn : 2 ≤ n) (h : n < p) :
    excess (triple β B m n p) = excess (wave β B m n) + excess (wave β B 0 p) := by
  have hh : ham (triple β B m n p) = ham (wave β B m n) + ham (wave β B 0 p) :=
    energy_triple β B m hn h (w := fun k => (radius k)⁻¹) (j := 0)
      (fun k => by simpa [weight] using inv_radius_abs_le k)
  unfold excess
  rw [mass_triple β B m hn h, hh]
  ring

theorem Y_triple (β B m R : ℝ) (hn : 2 ≤ n) (h : n < p) :
    Y R (triple β B m n p) = Y R (wave β B m n) + Y R (wave β B 0 p) :=
  split_energy (w := fun k => cap R k ^ 2) (separate β B m h)
    (Y_series (datum _ _ _ hn).2 R) (Y_series (datum _ _ _ (hn.trans h.le)).2 R)

theorem adv_triple (β B m : ℝ) (hn : 2 ≤ n) (h : n < p) :
    adv (triple β B m n p) (triple β B m n p) (1,n) =
      adv (wave β B m n) (wave β B m n) (1,n) := by
  unfold adv
  apply tsum_congr
  intro k
  simp only [interaction, triple, Pi.add_apply]
  by_cases hu : wave β B 0 p k = 0
  · by_cases hv : wave β B 0 p ((1,n)-k) = 0
    · simp [hu,hv]
    obtain ⟨h1,h2⟩ := remote_support hv
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    have hk : k.1 ≠ 0 := by omega
    have hk' : k.2 ≠ 0 := by
      intro h0
      rw [h0, sub_zero, abs_of_nonneg (by omega : 0 ≤ n)] at h2
      exact h.ne h2
    have hz : wave β B m n k = 0 := by simp [wave,crossWaves,hk,hk']
    simp [hu,hz]
  · obtain ⟨h1,h2⟩ := remote_support hu
    have hk : n - k.2 ≠ 0 := by
      intro h0
      rw [← sub_eq_zero.mp h0, abs_of_nonneg (by omega : 0 ≤ n)] at h2
      exact h.ne h2
    have hz (x : ℝ) (j : ℤ) : wave β B x j ((1,n)-k) = 0 :=
      by simp [wave,crossWaves,h1,hk]
    simp [hz]

theorem triple_admissible (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) (hL : 1 ≤ L)
    (hs : 65536 * (factor β * B) ≤ ν) (hm : 0 < m) (hc : 65536 * (30*m) ≤ ν * L^β)
    (hn : 2 ≤ n) (hl : L ≤ n) (hw : B / m ≤ n) (h : n < p) :
    Admissible β ν B L (triple β B m n p) := by
  have hnp : (n:ℝ) ≤ p := by exact_mod_cast h.le
  have hp := hn.trans h.le
  have hl' := hl.trans hnp
  have h1 := hL.trans hl
  have h2 := hL.trans hl'
  refine ⟨hB,hL,hs,?_,?_,fun j => ?_⟩
  · have hn' := pow_le_pow_left₀ (height_pos (β := β) hB (zero_lt_one.trans_le h1)).le
      (height_le hu hB h1 hm hw) 2
    have hp' := pow_le_pow_left₀ (height_pos (β := β) hB (zero_lt_one.trans_le h2)).le
      (height_le hu hB h2 hm (hw.trans hnp)) 2
    have hr : Real.sqrt (mass (triple β B m n p)) ≤ 3*m := by
      rw [Real.sqrt_le_iff, mass_triple β B m hn h, mass_eq β B m hn, mass_eq β B 0 hp]
      refine ⟨by positivity,?_⟩
      linarith only [hn',hp',sq_nonneg m]
    linarith only [hc,hr]
  · rw [excess_triple β B m hn h]
    linarith only [excess_cost hu hB hL m hn hl, excess_cost hu hB hL 0 hp hl',
      sq_nonneg (B*L^β)]
  · rw [Y_triple β B m _ hn h]
    linarith only [Y_bound hb hu hB m hn (scale_ge j), Y_bound hb hu hB 0 hp (scale_ge j),
      level_pos (β := β) hB (zero_lt_one.trans_le (scale_ge j))]

/-- Keep both lower frequencies fixed. The upper one can be chosen so large
that every choice of the earlier sufficient-condition parameters fails. -/
theorem outside_basin (hb : 0 < β) (hu : β ≤ 1) (hν : 0 < ν) (hB : 0 < B) (hL : 1 ≤ L)
    (hs : 65536 * (factor β * B) ≤ ν) (hm : 0 < m) (hc : 65536 * (30*m) ≤ ν * L^β)
    (hn : 2 ≤ n) (hl : L ≤ n) (hw : B / m ≤ n) (hH : 0 < H) :
    ∃ p : ℤ, n < p ∧ H < p ∧ Datum (triple β B m n p) ∧
      Admissible β ν B L (triple β B m n p) ∧ (∀ N A, ¬ InBasin β ν N A (triple β B m n p)) ∧
      2048*m^2 + H^2 < sob 5 (triple β B m n p) ∧
      adv (triple β B m n p) (triple β B m n p) (1,n) ≠ 0 := by
  let d := height β B n
  have hd : 0 < d := height_pos hB (zero_lt_one.trans_le (hL.trans hl))
  let K := max H (max (n:ℝ) (512*ν*(ν/d)^4))
  have hHK : H ≤ K := le_max_left _ _
  have hK := hH.trans_le hHK
  obtain ⟨p,hp,_,_,hkp,hk,_⟩ := frequency L B m K
  have hnp : (n:ℝ) < p := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_right _ _)) hkp
  have h : n < p := by exact_mod_cast hnp
  have hlow : 2048*m^2 ≤ sob 5 (wave β B m n) := by
    rw [wave, CrossWaves.sob_eq _ _ hn]
    linarith only [show 0 ≤ (1 + (n : ℝ))^10 * (height β B n)^2 by positivity]
  have hhigh : K^2 < sob 5 (wave β B 0 p) := by
    simpa using sob_large hb hB 0 hp hK hk
  have hsob : 2048*m^2 + K^2 < sob 5 (triple β B m n p) := by
    rw [sob_triple β B m hn h]
    exact add_lt_add_of_le_of_lt hlow hhigh
  refine ⟨p,h,hHK.trans_lt hkp,triple_datum β B m hn h,
    triple_admissible hb hu hB hL hs hm hc hn hl hw h,fun N A hi => ?_,?_,?_⟩
  · have he : d^2 ≤ excess (triple β B m n p) := by
      rw [excess_triple β B m hn h]
      exact (excess_bounds β B m hn).1.trans
        (le_add_of_nonneg_right (excess_nonneg (datum _ _ _ hp).2))
    have hceiling : 512*ν*(ν/d)^4 ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    have ht := basin_sob_ceiling hu hν hi hd he
    linarith only [ht,hsob,pow_le_pow_left₀ (by positivity) hceiling 2,sq_nonneg m]
  · exact (add_le_add_right (pow_le_pow_left₀ hH.le hHK 2) _).trans_lt hsob
  · rw [adv_triple β B m hn h]
    exact nonzero_adv β hB hm hn

end Waves

/-- The two criteria are separated even at arbitrarily large mass.
The nonzero interaction is witnessed at one mode fixed before H. -/
theorem separated_examples (hb : 0 < β) (hu : β ≤ 1) (hν : 0 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ (m L : ℝ) (n : ℤ), M < m ∧ 1 ≤ L ∧ 2 ≤ n ∧
      ∀ H : ℝ, 0 < H → ∃ a : Field, Datum a ∧ Admissible β ν B L a ∧
        (∀ N A, ¬ InBasin β ν N A a) ∧ a (1,0) = m ∧ M^2 < mass a ∧
        2048*m^2 + H^2 < sob 5 a ∧ adv a a (1,n) ≠ 0 := by
  obtain ⟨B,hB,hs⟩ := Waves.choose_B hb hν
  refine ⟨B,hB,fun M hM => ?_⟩
  let m := M + 1
  have hMm : M < m := lt_add_one _
  have hm := hM.trans hMm
  obtain ⟨L,hL,hc⟩ := Waves.choose_L hb hν hm
  obtain ⟨n,hn,hl,hw,_⟩ := Waves.frequency L B m 1
  refine ⟨m,L,n,hMm,hL,hn,fun H hH => ?_⟩
  obtain ⟨p,h,_,ha,hi,hd,hk,ht⟩ := Waves.outside_basin hb hu hν hB hL hs hm hc hn hl hw hH
  refine ⟨Waves.triple β B m n p,ha,hi,hd,?_,?_,hk,ht⟩
  · simp [Waves.triple, Waves.wave]
  · rw [Waves.mass_triple β B m hn h, Waves.mass_eq β B m hn,
      Waves.mass_eq β B 0 (hn.trans h.le)]
    linarith only [(sq_lt_sq₀ hM.le hm.le).mpr hMm,sq_nonneg m,
      sq_nonneg (Waves.height β B n),sq_nonneg (Waves.height β B p)]

end DSQG.Endpoint
