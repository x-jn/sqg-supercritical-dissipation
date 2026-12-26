/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.ExampleDyadic
public import Sqg.Synthesis.Fourier

/-!
# Interacting trigonometric polynomials with a finite dyadic tail

Each added mode lies on the vertical axis. Its support is disjoint from
the other modes, and it cannot affect the mixed output at the first
vertical frequency.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.Waves

variable {β B m : ℝ} {s : Finset ℕ} {i j : ℕ}

def columns (β B : ℝ) (s : Finset ℕ) : Field := ∑ j ∈ s, wave β B 0 (freq j)

def packet (β B m : ℝ) (i : ℕ) (s : Finset ℕ) : Field :=
  wave β B m (freq i) + columns β B s

@[simp] theorem packet_empty (β B m : ℝ) (i : ℕ) :
    packet β B m i ∅ = wave β B m (freq i) := by simp [packet,columns]

theorem packet_insert (β B m : ℝ) (i : ℕ) (hj : j ∉ s) :
    packet β B m i (insert j s) = packet β B m i s + wave β B 0 (freq j) := by
  unfold packet columns
  rw [Finset.sum_insert hj, add_comm (wave β B 0 (freq j)), ← add_assoc]

theorem packet_base (β B m : ℝ) (i : ℕ) (s : Finset ℕ) :
    packet β B m i s (1,0) = m := by
  simp [packet,columns,Finset.sum_apply,wave]

theorem packet_mixed (β B m : ℝ) (hi : 2 ≤ freq i) (s : Finset ℕ) :
    packet β B m i s (1,freq i) = 0 := by
  have hn : freq i ≠ 0 := by omega
  simp [packet,columns,Finset.sum_apply,wave,crossWaves,hn]

private theorem vertical_support {k : Mode} (h : wave β B 0 (freq j) k ≠ 0) :
    k.1 = 0 ∧ |k.2| = freq j := by
  by_contra he
  exact h (by simp [wave,crossWaves,he])

private theorem columns_support (hs : ∀ j ∈ s, i < j) {k : Mode} (h : columns β B s k ≠ 0) :
    k.1 = 0 ∧ freq i < |k.2| := by
  by_contra he
  apply h
  rw [columns, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_contra hz
  obtain ⟨h1,h2⟩ := vertical_support hz
  exact he ⟨h1,(freq_strict (hs j hj)).trans_eq h2.symm⟩

private theorem packet_separate (β B m : ℝ) (hij : i < j) (hj : j ∉ s) (k : Mode) :
    packet β B m i s k = 0 ∨ wave β B 0 (freq j) k = 0 := by
  by_cases hz : wave β B 0 (freq j) k = 0
  · exact .inr hz
  obtain ⟨h1,h2⟩ := vertical_support hz
  have ht (l : ℕ) (hl : l ≠ j) (x : ℝ) : wave β B x (freq l) k = 0 := by
    have hne : freq j ≠ freq l := freq_strict.injective.ne hl.symm
    simp [wave,crossWaves,h1,h2,hne]
  left
  rw [packet, Pi.add_apply, ht i hij.ne, zero_add, columns, Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => ht l (fun he => hj (he ▸ hl)) 0

private theorem add_data {a b : Field} (ha : Datum a) (hb : Datum b) : Datum (a+b) := by
  refine ⟨⟨?_,fun k => ?_⟩,fun j => ?_⟩
  · simp [ha.1.1,hb.1.1]
  · simp [ha.1.2,hb.1.2]
  · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg j k) (norm_nonneg _))
      (fun k => ?_) ((ha.2 j).add (hb.2 j))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg j k)

theorem packet_datum (β B m : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j) :
    Datum (packet β B m i s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [packet_empty]
    exact datum β B m hi
  | @insert j s hj ih =>
    rw [packet_insert β B m i hj]
    have hij := hs j (Finset.mem_insert_self _ _)
    have hs : ∀ l ∈ s, i < l := fun l hl => hs l (Finset.mem_insert_of_mem hl)
    exact add_data (ih hs) (datum _ _ _ (hi.trans (freq_strict hij).le))

private theorem add_scalar {a b : Field} (ha : Datum a) (hb : Datum b) (x : Point) :
    scalar (a+b) x = scalar a x + scalar b x := by
  apply ((add_data ha hb).2.hasSum_scalar x).unique
  exact ((ha.2.hasSum_scalar x).add (hb.2.hasSum_scalar x)).congr_fun
    (fun k => by simp [add_mul])

/-- The full trigonometric polynomial, using the normalization of scalar. -/
theorem packet_scalar (β B m : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j) (x : Point) :
    scalar (packet β B m i s) x = 2*m*Real.cos x.1 +
      2*height β B (scale i)*Real.cos (scale i*x.2) +
      ∑ j ∈ s, 2*height β B (scale j)*Real.cos (scale j*x.2) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [packet_empty,Finset.sum_empty,add_zero]
    simpa [wave] using CrossWaves.scalar_eq m (height β B (freq i)) hi x
  | @insert j s hj ih =>
    have hij := hs j (Finset.mem_insert_self _ _)
    have hs : ∀ l ∈ s, i < l := fun l hl => hs l (Finset.mem_insert_of_mem hl)
    have hj' := hi.trans (freq_strict hij).le
    have hv : scalar (wave β B 0 (freq j)) x =
        2*height β B (scale j)*Real.cos (scale j*x.2) := by
      simpa [wave] using CrossWaves.scalar_eq 0 (height β B (freq j)) hj' x
    rw [packet_insert β B m i hj,add_scalar (packet_datum _ _ _ hi hs) (datum _ _ _ hj'),
      ih hs,hv,Finset.sum_insert hj]
    ring

theorem packet_origin (β : ℝ) (hB : 0 < B) (m : ℝ) (hi : 2 ≤ freq i)
    (hs : ∀ j ∈ s, i < j) : 2*m < scalar (packet β B m i s) 0 := by
  rw [packet_scalar β B m hi hs]
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, Real.cos_zero, mul_one]
  have hp (j : ℕ) := height_pos (β := β) hB (zero_lt_one.trans_le (scale_ge j))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) (hp i)))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (hp j).le))

theorem energy_packet (β B m : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j)
    {w : Mode → ℝ} {r : ℕ} (hw : ∀ k, |w k| ≤ weight r k) :
    energy w (packet β B m i s) =
      energy w (wave β B m (freq i)) + ∑ j ∈ s, energy w (wave β B 0 (freq j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hij := hs j (Finset.mem_insert_self _ _)
    have hs : ∀ l ∈ s, i < l := fun l hl => hs l (Finset.mem_insert_of_mem hl)
    rw [packet_insert β B m i hj, Finset.sum_insert hj,
      add_comm (energy w (wave β B 0 (freq j))), ← add_assoc, ← ih hs]
    have ha := (packet_datum β B m hi hs).2.energy_series hw
    have hb := (datum β B 0 (hi.trans (freq_strict hij).le)).2.energy_series hw
    unfold energy
    rw [← ha.tsum_add hb]
    refine tsum_congr fun k => ?_
    rcases packet_separate β B m hij hj k with hk | hk <;> simp [hk]

theorem mass_packet (β B m : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j) :
    mass (packet β B m i s) = 2*m^2 + 2*power β B i + 2 * ∑ j ∈ s, power β B j := by
  have h : mass (packet β B m i s) =
      mass (wave β B m (freq i)) + ∑ j ∈ s, mass (wave β B 0 (freq j)) :=
    energy_packet β B m hi hs (w := fun _ => 1) (r := 0) (by simp [weight])
  rw [h,mass_eq β B m hi,freq_cast,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mass_eq β B 0 (hi.trans (freq_strict (hs j hj)).le),freq_cast,power]
  ring

theorem excess_packet (β B m : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j) :
    excess (packet β B m i s) =
      excess (wave β B m (freq i)) + ∑ j ∈ s, excess (wave β B 0 (freq j)) := by
  have hm : mass (packet β B m i s) =
      mass (wave β B m (freq i)) + ∑ j ∈ s, mass (wave β B 0 (freq j)) :=
    energy_packet β B m hi hs (w := fun _ => 1) (r := 0) (by simp [weight])
  have hh : ham (packet β B m i s) =
      ham (wave β B m (freq i)) + ∑ j ∈ s, ham (wave β B 0 (freq j)) :=
    energy_packet β B m hi hs (w := fun k => (radius k)⁻¹) (r := 0)
      (fun k => by simpa [weight] using inv_radius_abs_le k)
  unfold excess
  rw [hm,hh,Finset.sum_sub_distrib]
  ring

theorem Y_packet (β B m R : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j) :
    Y R (packet β B m i s) =
      Y R (wave β B m (freq i)) + ∑ j ∈ s, Y R (wave β B 0 (freq j)) := by
  refine energy_packet β B m hi hs (w := fun k => cap R k^2) (r := 10) (fun k => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (cap_nonneg _ _) (cap_le R k) 2).trans
    ((le_abs_self _).trans (weight_square 5 k))

/-- All added modes leave the mixed interaction unchanged. -/
theorem adv_packet (β B m : ℝ) (hi : 2 ≤ freq i) (hs : ∀ j ∈ s, i < j) :
    adv (packet β B m i s) (packet β B m i s) (1,freq i) =
      adv (wave β B m (freq i)) (wave β B m (freq i)) (1,freq i) := by
  unfold adv
  apply tsum_congr
  intro k
  simp only [interaction, packet, Pi.add_apply]
  by_cases hu : columns β B s k = 0
  · by_cases hv : columns β B s ((1,freq i)-k) = 0
    · simp [hu,hv]
    obtain ⟨h1,h2⟩ := columns_support hs hv
    simp only [Prod.fst_sub,Prod.snd_sub] at h1 h2
    have hk : k.1 ≠ 0 := by omega
    have hk' : k.2 ≠ 0 := by
      intro h0
      rw [h0, sub_zero, abs_of_nonneg (by omega : 0 ≤ freq i)] at h2
      exact (lt_irrefl _ h2)
    have hz : wave β B m (freq i) k = 0 := by simp [wave,crossWaves,hk,hk']
    simp [hu,hz]
  · obtain ⟨h1,h2⟩ := columns_support hs hu
    have hk : freq i - k.2 ≠ 0 := by
      intro h0
      rw [← sub_eq_zero.mp h0, abs_of_nonneg (by omega : 0 ≤ freq i)] at h2
      exact (lt_irrefl _ h2)
    have hz : wave β B m (freq i) ((1,freq i)-k) = 0 := by simp [wave,crossWaves,h1,hk]
    have hz' : columns β B s ((1,freq i)-k) = 0 := by
      by_contra h
      have h' := (columns_support hs h).1
      simp [h1] at h'
    simp [hz,hz']

end DSQG.Endpoint.Waves
