/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Defs

/-!
# Low-frequency cost in a directed row

The disk of radius N is contained in an integer square. Cauchy–Schwarz
on this square bounds the low part of every row by a common multiple
of the square root of the mass. The high part keeps its original phases.
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

/-- A quadratic cutoff bound, zero for any nonpositive cutoff. -/
def lowBudget (N M : ℝ) : ℝ :=
  24 * max N 0 * ((2 * max N 0 + 1) * Real.sqrt M)

theorem lowBudget_nonneg (N M : ℝ) : 0 ≤ lowBudget N M := by
  have h : 0 ≤ max N 0 := le_max_right _ _
  unfold lowBudget
  positivity

lemma disk_square_bound (N : ℝ) :
    ∃ s : Finset Mode, (∀ p, radius p ≤ N → p ∈ s) ∧
      (s.card : ℝ) ≤ (2 * max N 0 + 1)^2 := by
  let x := max N 0
  let n := ⌊x⌋
  let I := Finset.Icc (-n) n
  have hx : 0 ≤ x := le_max_right _ _
  have hn : 0 ≤ n := Int.le_floor.mpr (by simpa using hx)
  have hi : (I.card : ℤ) = n + 1 - -n := Int.card_Icc_of_le (-n) n (by omega)
  have hc : (I.card : ℝ) ≤ 2 * x + 1 := by
    have hcast : (I.card : ℝ) = (n : ℝ) + 1 - -(n : ℝ) := by exact_mod_cast hi
    have hnf : (n : ℝ) ≤ x := Int.floor_le _
    linarith
  have hmem (z : ℤ) (hz : |(z : ℝ)| ≤ N) : z ∈ I := by
    have hzx : |(z : ℝ)| ≤ x := hz.trans (le_max_left N 0)
    have hz' : |z| ≤ n := Int.le_floor.mpr (by simpa using hzx)
    exact Finset.mem_Icc.mpr (abs_le.mp hz')
  refine ⟨I ×ˢ I, fun p hp => Finset.mem_product.mpr
    ⟨hmem _ ((abs_fst_le_radius p).trans hp), hmem _ ((abs_snd_le_radius p).trans hp)⟩, ?_⟩
  rw [Finset.card_product, Nat.cast_mul, ← sq]
  exact pow_le_pow_left₀ (by positivity) hc 2

private lemma low_mass {a : Field} (ha : Rapid a) {M : ℝ} (hm : mass a ≤ M)
    (s : Finset Mode) : ∑ p ∈ s, ‖a p‖ ≤ Real.sqrt s.card * Real.sqrt M := by
  have hs := ha.summable_norm
  have hs₂ : Summable (fun p => ‖a p‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hs.mul_left (∑' p, ‖a p‖))
    intro p
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hs.le_tsum p (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  have h₂ : ∑ p ∈ s, ‖a p‖^2 ≤ mass a := by
    simpa only [mass, energy, one_mul] using hs₂.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun p => ‖a p‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h₂.trans hm))
    (Real.sqrt_nonneg _))

theorem low_budget {a : Field} (ha : Rapid a) {M : ℝ} (hm : mass a ≤ M) (N : ℝ) :
    ∀ F : Mode → ℝ, (∀ p, 0 ≤ F p) → (∀ p, F p ≤ 24 * (radius p * ‖a p‖)) →
      (∑' p, F p) ≤ lowBudget N M + (∑' p, if N < radius p then F p else 0) := by
  intro F h0 hF
  obtain ⟨s, hs, hc⟩ := disk_square_bound N
  let lo := fun p => if N < radius p then 0 else F p
  let hi := fun p => if N < radius p then F p else 0
  have hl (p : Mode) (hp : p ∉ s) : lo p = 0 :=
    ite_eq_left (lt_of_not_ge (mt (hs p) hp))
  have hls : Summable lo := summable_of_ne_finset_zero hl
  have hfs : Summable F :=
    Summable.of_nonneg_of_le h0 hF (ha.summable_radius.mul_left 24)
  have hhs : Summable hi := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hfs <;>
      unfold hi <;> split <;> first | exact h0 p | exact le_rfl
  have he (p : Mode) : F p = lo p + hi p := by
    unfold lo hi
    split <;> simp
  rw [tsum_congr he, hls.tsum_add hhs, tsum_eq_sum hl]
  refine add_le_add ?_ le_rfl
  have hx : 0 ≤ max N 0 := le_max_right _ _
  calc
    _ ≤ 24 * max N 0 * ∑ p ∈ s, ‖a p‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun p _ => ?_)
      unfold lo
      split
      · positivity
      · rename_i hp
        rw [mul_assoc]
        exact (hF p).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((le_of_not_gt hp).trans (le_max_left _ _))
            (norm_nonneg _)) (by norm_num))
    _ ≤ lowBudget N M := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (low_mass ha hm s).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by positivity, hc⟩) (Real.sqrt_nonneg _))

end DSQG.Directed
