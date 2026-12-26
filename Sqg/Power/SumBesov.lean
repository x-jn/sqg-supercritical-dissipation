/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumBlocks
public import Sqg.Power.SumDivergence

/-!
# Dyadic Besov obstructions for every positive finite summation exponent

The shell selection argument avoids convexity restrictions when q < 1.
All moment estimates in this module apply to square-summable spectra.
-/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Filter Topology
open Endpoint (scale)

variable {β q A M : ℝ} {b : ℕ → ℝ} {a : Field}

/-- Finite weighted sum of q-th powers of the critical shell seminorms. -/
def shellSum (β q : ℝ) (b : ℕ → ℝ) (J : ℕ) (a : Field) :=
  ∑ i ∈ Finset.range J, b i * (block β i a)^(q/2)

def shellFactor (β q A : ℝ) := (Sum.threshold β A)^(q/2) / Sum.cost (β/2*(q/2))

theorem shellFactor_pos (hb : 0 < β) (hq : 0 < q) (hA : 0 < A) :
    0 < shellFactor β q A :=
  div_pos (Real.rpow_pos_of_pos (Sum.threshold_pos hb hA) _)
    (Sum.cost_pos (mul_pos (half_pos hb) (half_pos hq)))

private theorem shell_entry (hb : 0 < β) (hu : β ≤ 1) (hq : 0 < q) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (ha : Summable (fun k => ‖a k‖^2))
    {j J : ℕ} (hJ : 5*j ≤ J) (hleak : 1 / (scale j)^β * mass a ≤ A/2)
    (hf : A * (scale j)^β ≤ U β (scale j) a) :
    (Sum.threshold β A)^(q/2) * b (5*j) ≤
      ∑ i ∈ Finset.range J, Sum.kernel (β/2*(q/2)) i j *
        (b i * (block β i a)^(q/2)) := by
  obtain ⟨i, hi, hw⟩ := Sum.witness hb hu hA ha hleak hf
  have hp := (Sum.threshold_pos hb hA).le
  have hm' := hm (Finset.mem_range.mp hi).le
  have he := Real.rpow_le_rpow hp hw (half_pos hq).le
  rw [Real.mul_rpow (Sum.kernel_pos _ _ _).le (Sum.block_pos _ _ _), Sum.kernel_pow,
    Sum.kernel_comm _ j i] at he
  have hn (k : ℕ) : 0 ≤ Sum.kernel (β/2*(q/2)) k j * (b k * (block β k a)^(q/2)) :=
    mul_nonneg (Sum.kernel_pos _ _ _).le (mul_nonneg (h0 _)
      (Real.rpow_nonneg (Sum.block_pos _ _ _) _))
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => hn k) (Finset.range_mono hJ hi))
  exact (mul_le_mul he hm' (h0 _) ((Real.rpow_nonneg hp _).trans he)).trans_eq (by ring)

/-- Uniform in the upper cutoff J and the input field once a mass bound
is fixed. The exponent q need not be at least one. -/
theorem lower_besov (hb : 0 < β) (hu : β ≤ 1) (hq : 0 < q) (hA : 0 < A) (M : ℝ) :
    ∃ i : ℕ, ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → Antitone b →
      ∀ {a : Field}, Summable (fun k => ‖a k‖^2) → mass a ≤ M →
      ∀ {J : ℕ} (s : Finset ℕ), (∀ j ∈ s, i ≤ j) → (∀ j ∈ s, 5*j ≤ J) →
      (∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) →
      shellFactor β q A * ∑ j ∈ s, b (5*j) ≤ shellSum β q b J a := by
  obtain ⟨i,hi⟩ := Sum.start hb hA M
  refine ⟨i,?_⟩
  intro b h0 hm a ha hM J s hs hJ hf
  have hleak (j : ℕ) (hj : j ∈ s) : 1 / (scale j)^β * mass a ≤ A/2 := by
    have hp := Real.rpow_pos_of_pos (Sum.positive j) β
    exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 1 / (scale j)^β)).trans
      (hi j (hs j hj))
  have hd := mul_pos (half_pos hb) (half_pos hq)
  rw [shellFactor,div_mul_eq_mul_div, div_le_iff₀' (Sum.cost_pos hd), Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j hj => shell_entry hb hu hq hA h0 hm ha
    (hJ j hj) (hleak j hj) (hf j hj))).trans ?_
  rw [Finset.sum_comm, shellSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Sum.kernel_sum hd k s)
    (mul_nonneg (h0 _) (Real.rpow_nonneg (Sum.block_pos _ _ _) _))

end DSQG.Power
