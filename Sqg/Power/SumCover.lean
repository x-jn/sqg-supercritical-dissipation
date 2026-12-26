/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.SumShells

/-!
# Counting cutoffs with a logarithmic cost per shell

Only shells above a fixed threshold are counted. A shell of critical
energy E can witness at most 1 + 2 log(E/θ) / log(2^(β/2)) cutoffs.
-/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Endpoint (scale)
open DSQG.Power.Sum (threshold threshold_pos kernel)

variable {β A x : ℝ} {a : Field} {b : ℕ → ℝ}

/-- Logarithmic upper bound on the number of cutoffs served by a shell
of energy x. Shells strictly below threshold incur zero cost. -/
def cover (β A x : ℝ) : ℝ :=
  if threshold β A ≤ x then
    1 + 2 * (Real.log (x / threshold β A) / Real.log ((2:ℝ)^(β/2)))
  else 0

def coverSum (β A : ℝ) (b : ℕ → ℝ) (J : ℕ) (a : Field) :=
  ∑ i ∈ Finset.range J, b i * cover β A (block β i a)

theorem cover_nonneg (hb : 0 < β) (hA : 0 < A) (x : ℝ) :
    0 ≤ cover β A x := by
  have hp := Real.log_pos (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (half_pos hb))
  unfold cover
  split
  · rename_i h
    have hl := Real.log_nonneg ((one_le_div (threshold_pos hb hA)).mpr h)
    positivity
  · exact le_rfl

namespace Sum

private theorem distance (hb : 0 < β) (hA : 0 < A) {i j : ℕ}
    (hw : threshold β A ≤ kernel (β/2) j i * x) :
    threshold β A ≤ x ∧
    (((j-i)+(i-j) : ℕ):ℝ) ≤ Real.log (x / threshold β A) / Real.log ((2:ℝ)^(β/2)) := by
  have hc := threshold_pos hb hA
  have hpow := Real.rpow_pos_of_pos (positive ((j-i)+(i-j))) (β/2)
  rw [kernel, le_inv_mul_iff₀' hpow] at hw
  have hbase := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (half_pos hb)
  refine ⟨(le_mul_of_one_le_right hc.le
    (Real.one_le_rpow (Endpoint.scale_ge _) (half_pos hb).le)).trans hw,?_⟩
  rw [le_div_iff₀ (Real.log_pos hbase),← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀' hc]
  simpa only [scale, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm _ (β/2)] using hw

/-- No assumption of disjointness on the different witnesses. -/
theorem cover_card (hb : 0 < β) (hA : 0 < A) {i : ℕ}
    (s : Finset ℕ) (hw : ∀ j ∈ s, threshold β A ≤ kernel (β/2) j i * x) :
    (s.card : ℝ) ≤ cover β A x := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simpa using cover_nonneg hb hA x
  let m := s.min' h
  let n := s.max' h
  have hm : m ∈ s := Finset.min'_mem _ _
  have hn : n ∈ s := Finset.max'_mem _ _
  have hl : m ≤ n := Finset.min'_le _ _ hn
  have hs : s ⊆ Finset.Icc m n := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  obtain ⟨hp,hm'⟩ := distance hb hA (hw m hm)
  have hn' := (distance hb hA (hw n hn)).2
  have hd : s.card ≤ 1 + ((m-i)+(i-m)) + ((n-i)+(i-n)) := by omega
  have hd' : (s.card:ℝ) ≤ 1 + (((m-i)+(i-m) : ℕ):ℝ) + (((n-i)+(i-n) : ℕ):ℝ) := by
    exact_mod_cast hd
  rw [cover, ite_eq_left hp]
  linarith only [hd',hm',hn']

private def admission (β A x : ℝ) (j i : ℕ) : ℝ :=
  if threshold β A ≤ kernel (β/2) j i * x then 1 else 0

private theorem count_at (hb : 0 < β) (hA : 0 < A) (i : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, admission β A x j i ≤ cover β A x := by
  unfold admission
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact cover_card hb hA _ (fun _ hj => (Finset.mem_filter.mp hj).2)

theorem cover_weighted (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A)
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b)
    (ha : Summable (fun k => ‖a k‖^2)) {J : ℕ} (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 / (scale j)^β * mass a ≤ A/2)
    (hJ : ∀ j ∈ s, 5*j ≤ J) (hf : ∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) :
    ∑ j ∈ s, b (5*j) ≤ coverSum β A b J a := by
  calc
    _ ≤ ∑ j ∈ s, ∑ i ∈ Finset.range J, b i * admission β A (block β i a) j i := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨i,hi,hw⟩ := witness hb hu hA ha (hs j hj) (hf j hj)
      have hn (k : ℕ) : 0 ≤ b k * admission β A (block β k a) j k := by
        refine mul_nonneg (h0 _) ?_
        unfold admission
        split <;> norm_num
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => hn k)
        (Finset.range_mono (hJ j hj) hi))
      rw [admission, ite_eq_left hw,mul_one]
      exact hm (Finset.mem_range.mp hi).le
    _ ≤ _ := by
      rw [Finset.sum_comm,coverSum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (count_at hb hA i s) (h0 _)

end Sum

/-- The same uniform entry scale works for all fields, observation
cutoffs and decreasing nonnegative weight sequences. -/
theorem lower_cover (hb : 0 < β) (hu : β ≤ 1) (hA : 0 < A) (M : ℝ) :
    ∃ i : ℕ, ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → Antitone b →
      ∀ {a : Field}, Summable (fun k => ‖a k‖^2) → mass a ≤ M →
      ∀ {J : ℕ} (s : Finset ℕ), (∀ j ∈ s, i ≤ j) → (∀ j ∈ s, 5*j ≤ J) →
      (∀ j ∈ s, A * (scale j)^β ≤ U β (scale j) a) →
      ∑ j ∈ s, b (5*j) ≤ coverSum β A b J a := by
  obtain ⟨i,hi⟩ := Sum.start hb hA M
  refine ⟨i,?_⟩
  intro b h0 hm a ha hM J s hs hJ hf
  refine Sum.cover_weighted hb hu hA h0 hm ha s (fun j hj => ?_) hJ hf
  exact (mul_le_mul_of_nonneg_left hM
    (one_div_nonneg.mpr (Real.rpow_nonneg (Sum.positive _).le _))).trans (hi j (hs j hj))

end DSQG.Power
