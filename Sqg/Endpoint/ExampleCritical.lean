/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.ExampleSeries

/-!
# Admissible data with unbounded critical Sobolev tails

The first two frequencies are chosen once. Above any prescribed cutoff
we may add arbitrarily many dyadic frequencies. Each adds exactly B²/32
to the squared homogeneous critical Sobolev seminorm. The same parameters
work for the entire family of trigonometric polynomials.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint

variable {β ν B L m R M H : ℝ} {a : Field} {s : Finset ℕ} {i : ℕ} {n : ℤ}

def criticalWeight (β R : ℝ) (k : Mode) : ℝ :=
  if R < radius k then (radius k ^ (2-β))^2 else 0

/-- The squared homogeneous Sobolev seminorm of order 2−β above R. -/
def criticalTail (β R : ℝ) (a : Field) : ℝ := energy (criticalWeight β R) a

theorem criticalWeight_nonneg (β R : ℝ) (k : Mode) : 0 ≤ criticalWeight β R k := by
  unfold criticalWeight
  split <;> positivity

theorem criticalWeight_le (hb : 0 < β) (hR : 1 ≤ R) (k : Mode) :
    criticalWeight β R k ≤ weight 5 k ^ 2 := by
  unfold criticalWeight
  split
  · rename_i hk
    have h1 := hR.trans hk.le
    have h : radius k ^ (2-β) ≤ radius k ^ 5 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (show 2-β ≤ (5:ℝ) by linarith)
    exact pow_le_pow_left₀ (Real.rpow_nonneg (radius_nonneg k) _)
      (h.trans (pow_le_pow_left₀ (radius_nonneg k) (le_add_of_nonneg_left zero_le_one) 5)) 2
  · exact sq_nonneg _

theorem criticalWeight_bound (hb : 0 < β) (hR : 1 ≤ R) (k : Mode) :
    |criticalWeight β R k| ≤ weight 10 k := by
  rw [abs_of_nonneg (criticalWeight_nonneg _ _ _)]
  exact (criticalWeight_le hb hR k).trans ((le_abs_self _).trans (weight_square 5 k))

theorem criticalTail_nonneg (β R : ℝ) (a : Field) : 0 ≤ criticalTail β R a :=
  tsum_nonneg fun k => mul_nonneg (criticalWeight_nonneg β R k) (sq_nonneg _)

theorem criticalTail_le (hb : 0 < β) (hR : 1 ≤ R) (ha : Rapid a) :
    criticalTail β R a ≤ sob 5 a :=
  (ha.energy_series (criticalWeight_bound hb hR)).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (criticalWeight_le hb hR k) (sq_nonneg _))
    (ha.energy_series (weight_square 5))

namespace Waves

/-- One vertical pair above the chosen cutoff makes a contribution
independent of its frequency. -/
theorem critical_vertical (β B : ℝ) (hn : 2 ≤ n) (hr : R < n) :
    criticalTail β R (wave β B 0 n) = B^2/32 := by
  let t : Finset Mode := {(0,n),(0,-n)}
  unfold criticalTail energy
  rw [tsum_eq_sum (s := t)]
  · have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : (0:ℤ) < n)
    have hr₁ : radius (0,n) = n := by simp [radius, Real.sqrt_sq hp.le]
    have hr₂ : radius (0,-n) = n := by simpa using (radius_neg (0,n)).trans hr₁
    have hne : (0, n) ∉ ({(0,-n)} : Finset Mode) := by simp [show n ≠ -n by omega]
    unfold t
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hw : wave β B 0 n (0,-n) = (height β B n : ℂ) := by
      simp [wave, crossWaves, abs_of_nonneg (by omega : 0 ≤ n)]
    have hw' : wave β B 0 n (0,n) = (height β B n : ℂ) := CrossWaves.second _ _ hn
    have he : (n:ℝ) ^ (2-β) * height β B n = B/8 := by
      rw [height_eq β B hp, mul_left_comm, ← Real.rpow_add hp,
        show 2-β+(β-2) = 0 by ring, Real.rpow_zero,mul_one]
    simp only [hw, hw', criticalWeight, hr₁, hr₂, ite_eq_left hr, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← mul_pow, he]
    ring
  · rintro ⟨x,y⟩ hk
    simp only [t, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    have hy : ¬ (x = 0 ∧ |y| = n) := by
      rintro ⟨hx,hy⟩
      rcases eq_or_eq_neg_of_abs_eq hy with h | h
      · exact hk (.inl ⟨hx,h⟩)
      · exact hk (.inr ⟨hx,h⟩)
    simp [wave,crossWaves,hy]

theorem critical_packet (hb : 0 < β) (hR : 1 ≤ R) (B m : ℝ) (hi : 2 ≤ freq i)
    (hs : ∀ j ∈ s, i < j) (hr : ∀ j ∈ s, R < scale j) :
    criticalTail β R (packet β B m i s) =
      criticalTail β R (wave β B m (freq i)) + s.card * (B^2/32) := by
  unfold criticalTail
  rw [energy_packet β B m hi hs (criticalWeight_bound hb hR)]
  congr 1
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact critical_vertical β B (hi.trans (freq_strict (hs j hj)).le)
    (by simpa using hr j hj : R < freq j)

theorem packet_excess (hu : β ≤ 1) (hB : 0 < B) (m : ℝ) (hi : 2 ≤ freq i)
    (hs : ∀ j ∈ s, i < j) :
    power β B i ≤ excess (packet β B m i s) ∧
      excess (packet β B m i s) ≤ 4 * excess (wave β B m (freq i)) := by
  have he : power β B i ≤ excess (wave β B m (freq i)) := by
    simpa [power] using (excess_bounds β B m hi).1
  rw [excess_packet β B m hi hs]
  constructor
  · exact he.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
      excess_nonneg (datum _ _ _ (hi.trans (freq_strict (hs j hj)).le)).2))
  · have ht : ∑ j ∈ s, excess (wave β B 0 (freq j)) ≤ 2 * ∑ j ∈ s, power β B j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      simpa [power] using (excess_bounds β B 0 (hi.trans (freq_strict (hs j hj)).le)).2
    have hp := power_sum (s := s) (i := i+1) hu hB (fun j hj => hs j hj)
    linarith only [ht,hp,power_ratio hu hB i,he,power_nonneg β B i]

theorem packet_admissible (hb : 0 < β) (hu : β ≤ 1) (hB : 0 < B) (hL : 1 ≤ L)
    (hs : 65536 * (factor β * B) ≤ ν) (hm : 0 < m) (hc : 65536 * (30*m) ≤ ν * L^β)
    (hi : 2 ≤ freq i) (hl : L ≤ scale i) (hw : B / m ≤ scale i)
    (ht : ∀ j ∈ s, i < j) : Admissible β ν B L (packet β B m i s) := by
  refine ⟨hB,hL,hs,?_,?_,fun j => ?_⟩
  · have hp : power β B i ≤ m^2 := pow_le_pow_left₀
      (height_pos (β := β) hB (zero_lt_one.trans_le (scale_ge i))).le
      (height_le hu hB (scale_ge i) hm hw) 2
    have hq := power_sum (s := s) (i := i) hu hB (fun j hj => (ht j hj).le)
    have hr : Real.sqrt (mass (packet β B m i s)) ≤ 3*m := by
      rw [Real.sqrt_le_iff, mass_packet β B m hi ht]
      exact ⟨by positivity, by linarith only [hp,hq,sq_nonneg m]⟩
    linarith only [hc,hr]
  · have hp := (packet_excess hu hB m hi ht).2
    have he := excess_cost hu hB hL m hi (by simpa using hl)
    linarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg (zero_le_one.trans hL) 4),he]
  · rw [Y_packet β B m _ hi ht]
    have hg := Y_sum (s := s) hb hu hB (fun l hl => hi.trans (freq_strict (ht l hl)).le) j
    linarith only [hg,Y_bound hb hu hB m hi (scale_ge j),
      level_pos (β := β) hB (zero_lt_one.trans_le (scale_ge j))]

theorem choose_columns (hB : 0 < B) (R K : ℝ) (i : ℕ) :
    ∃ s : Finset ℕ, (∀ j ∈ s, i < j) ∧ (∀ j ∈ s, R < scale j) ∧
      K < s.card * (B^2/32) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  obtain ⟨J,hJ⟩ := exists_nat_gt (K / (B^2/32))
  let k := max (i+1) r
  refine ⟨Finset.Ico k (k+J),fun j hj => ?_,fun j hj => ?_,?_⟩
  · exact (le_max_left _ r).trans (Finset.mem_Ico.mp hj).1
  · exact hr.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      ((le_max_right _ r).trans (Finset.mem_Ico.mp hj).1))
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    exact (div_lt_iff₀ (by positivity)).mp hJ

end Waves

/-- The criterion imposes no upper bound on the critical Sobolev seminorm
even above an arbitrary prescribed frequency. The two base frequencies,
their amplitudes, and B and L are fixed before R and H are specified. -/
theorem critical_examples (hb : 0 < β) (hu : β ≤ 1) (hν : 0 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ (m L : ℝ) (n : ℤ), M < m ∧ 1 ≤ L ∧ 2 ≤ n ∧
      ∀ R H : ℝ, 1 ≤ R → 0 < H → ∃ a : Field, Datum a ∧ Admissible β ν B L a ∧
        (∀ N A, ¬ InBasin β ν N A a) ∧ a (1,0) = m ∧ M^2 < mass a ∧
        2*m < scalar a 0 ∧ H^2 < criticalTail β R a ∧ 2048*m^2 + H^2 < sob 5 a ∧
        a (1,n) = 0 ∧ adv a a (1,n) ≠ 0 := by
  obtain ⟨B,hB,hs⟩ := Waves.choose_B hb hν
  refine ⟨B,hB,fun M hM => ?_⟩
  let m := M + 1
  have hMm : M < m := lt_add_one _
  have hm := hM.trans hMm
  obtain ⟨L,hL,hc⟩ := Waves.choose_L hb hν hm
  obtain ⟨n,hn,hl,hw,_,_,i,hni⟩ := Waves.frequency L B m 1
  have he : n = Waves.freq i := by exact_mod_cast (hni.trans (Waves.freq_cast i).symm)
  subst n
  rw [Waves.freq_cast] at hl hw
  let d := Waves.height β B (scale i)
  have hd : 0 < d := Waves.height_pos hB (zero_lt_one.trans_le (scale_ge i))
  refine ⟨m,L,Waves.freq i,hMm,hL,hn,fun R H hR _ => ?_⟩
  let K := max (2048*m^2 + H^2) ((512*ν*(ν/d)^4)^2)
  obtain ⟨s,ht,hr,hk⟩ := Waves.choose_columns hB R K i
  let a := Waves.packet β B m i s
  have ha : Datum a := Waves.packet_datum _ _ _ hn ht
  have htail : K < criticalTail β R a := by
    unfold a
    rw [Waves.critical_packet hb hR B m hn ht hr]
    exact hk.trans_le (le_add_of_nonneg_left (criticalTail_nonneg _ _ _))
  have hsob := htail.trans_le (criticalTail_le hb hR ha.2)
  have h1 : 2048*m^2 + H^2 ≤ K := le_max_left _ _
  refine ⟨a,ha,Waves.packet_admissible hb hu hB hL hs hm hc hn hl hw ht,
    fun N A hi => ?_,Waves.packet_base _ _ _ _ _,?_,Waves.packet_origin β hB m hn ht,?_,h1.trans_lt hsob,
    Waves.packet_mixed _ _ _ hn s,?_⟩
  · have hex : d^2 ≤ excess a := (Waves.packet_excess hu hB m hn ht).1
    exact (basin_sob_ceiling hu hν hi hd hex).not_ge ((le_max_right _ _).trans hsob.le)
  · unfold a
    rw [Waves.mass_packet β B m hn ht]
    linarith only [(sq_lt_sq₀ hM.le hm.le).mpr hMm, sq_nonneg m,
      Waves.power_nonneg β B i,
      Finset.sum_nonneg (s := s) (fun j _ => Waves.power_nonneg β B j)]
  · exact (le_add_of_nonneg_left (show 0 ≤ 2048*m^2 by positivity)).trans_lt (h1.trans_lt htail)
  · unfold a
    rw [Waves.adv_packet β B m hn ht]
    exact Waves.nonzero_adv β hB hm hn

end DSQG.Endpoint
