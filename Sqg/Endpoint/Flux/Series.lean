/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Flux.Pair
public import Sqg.Endpoint.Geometry

/-!
# Absolute summation of the cutoff flux and its majorant

All changes of variables below are permutations of pairs (k,p), where k
is the output frequency. In particular there are no excluded zero modes.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.FluxData

private def test (N : ℝ) (a : Field) : Field := fun k => (cap N k : ℂ) * a k

private lemma rapid_test {a : Field} (ha : Rapid a) (N : ℝ) : Rapid (test N a) := by
  intro n
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg n k) (norm_nonneg _))
    (fun k => ?_) (ha (n+5))
  rw [test, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cap_nonneg _ _)]
  have h := cap_le N k
  rw [weight] at h
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (pow_nonneg (add_nonneg zero_le_one (radius_nonneg k)) _)

lemma cap_weight (N : ℝ) (k : Mode) : |cap N k ^ 2| ≤ weight 10 k := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (cap_nonneg N k) (cap_le N k) 2).trans_eq (by unfold weight; ring)

private lemma summable_cap_sq {a : Field} (ha : Rapid a) (N : ℝ) :
    Summable (fun k => |cap N k ^ 2| * ‖a k‖) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (cap_weight N k) (norm_nonneg _)) (ha 10)

private lemma factor (N : ℝ) (a : Field) (k p : Mode) :
    pair (test N a k) (interaction a (test N a) k p) =
      cap N k * cap N (k-p) * pair (a k) (interaction a a k p) := by
  unfold test interaction pair
  rw [show star ((cap N k : ℂ) * a k) *
      (↑(coupling p (k-p)) * a p * (↑(cap N (k-p)) * a (k-p))) =
      ↑(cap N k * cap N (k-p)) *
      (star (a k) * (↑(coupling p (k-p)) * a p * a (k-p))) by
        rw [star_mul, Complex.ofReal_mul]
        simp only [Complex.star_def, Complex.conj_ofReal]
        ring]
  simp

/-- Subtract the signed transport of the cutoff field using its skew identity. -/
private lemma action_total {a : Field} (ha : Datum a) (N : ℝ) :
    HasSum (fun kp : Mode × Mode => action N a kp.1 kp.2) (flux N a) := by
  have ht := rapid_test ha.2 N
  have h₁ := summable_weighted_triad (w := fun k => cap N k ^ 2) (c := a)
    ha.2 ha.2 (summable_cap_sq ha.2 N)
  have h₂ := summable_triad ha.2 ht ht
  have hx : (∑' v : Mode × Mode,
      cap N v.1 ^ 2 * pair (a v.1) (interaction a a v.1 v.2)) = flux N a := by
    rw [h₁.tsum_prod]
    simp only [flux, pair_adv_tsum ha.2 ha.2, ← tsum_mul_left]
  have hy : (∑' v : Mode × Mode, pair (test N a v.1) (interaction a (test N a) v.1 v.2)) =
      0 := by
    rw [h₂.tsum_prod]
    simpa only [pair_adv_tsum ha.2 ht] using adv_cancel ha.2 ht ha.1
  have hz := h₁.hasSum.sub h₂.hasSum
  rw [hx, hy, sub_zero] at hz
  apply hz.congr_fun
  rintro ⟨k,p⟩
  rw [factor,action]
  ring

private def flip : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1,v.1-v.2)
  invFun v := (v.1,v.1-v.2)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨k,p⟩; simp

private def shift : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1-v.2,v.2)
  invFun v := (v.1+v.2,v.2)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := by rintro ⟨k,p⟩; simp

lemma sym_total {a : Field} (ha : Datum a) (N : ℝ) :
    HasSum (fun v : Mode × Mode => action N a v.1 v.2 + action N a v.1 (v.1-v.2))
      (2 * flux N a) := by
  rw [two_mul]
  have h := action_total ha N
  exact h.add (flip.hasSum_iff.mpr h)

lemma budget_total {a : Field} {N L : ℝ}
    (h : HasSum (fun v : Mode × Mode => charge N a v.1 v.2) L) :
    HasSum (fun v : Mode × Mode => budget N a v.1 v.2) (4 * L) := by
  have h' := h.add (shift.hasSum_iff.mpr h)
  rw [show 4 * L = L + L + (L + L) by ring]
  apply (h'.add (flip.hasSum_iff.mpr h')).congr_fun
  rintro ⟨k,p⟩
  simp only [budget, Function.comp_apply, flip, shift, Equiv.coe_fn_mk, sub_sub_cancel]

private lemma kernel_sum {a : Field} (ha : Rapid a) (R : ℝ) :
    HasSum (fun p => kernel R p * ‖a p‖) (grad R a) := by
  have hs : Summable (fun p => kernel R p * ‖a p‖) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (kernel_nonneg _ _) (norm_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (kernel_le _ _) (norm_nonneg _)) ha.summable_radius
  exact hs.hasSum

lemma charge_nonneg (N : ℝ) (a : Field) (k p : Mode) : 0 ≤ charge N a k p :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (kernel_nonneg _ _) (norm_nonneg _))

/-- Sum first in the input variable of the gradient kernel. The only
frequencies charged are those where the cutoff weight is nonzero. -/
lemma charge_total {β N : ℝ} {a : Field} (ha : Rapid a) {M B : ℝ}
    (hg : ∀ R : ℝ, 1 ≤ R → grad R a ≤ M + B * R^β)
    (hY : Summable (fun k => cap N k ^ 2 * ‖a k‖^2))
    (hD : Summable (fun k => cap N k ^ 2 * radius k ^ β * ‖a k‖^2)) :
    ∃ L : ℝ, HasSum (fun v : Mode × Mode => charge N a v.1 v.2) L ∧
      L ≤ M * Y N a + B * D β N a := by
  have hY₀ : 0 ≤ (fun k => cap N k ^ 2 * ‖a k‖^2) :=
    fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht := hY.mul_of_nonneg ha.summable_radius hY₀
    (fun k => mul_nonneg (radius_nonneg k) (norm_nonneg _))
  have hs : Summable (fun v : Mode × Mode => charge N a v.1 v.2) := by
    refine Summable.of_nonneg_of_le (fun v => charge_nonneg N a v.1 v.2) ?_ ht
    rintro ⟨k,p⟩
    rw [charge, amplitude, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (kernel_le _ _) (norm_nonneg _)) (hY₀ k)
  refine ⟨_,hs.hasSum,?_⟩
  have hsum := hs.hasSum.prod_fiberwise
    (fun k => (kernel_sum ha (radius k)).mul_left (amplitude N a k ^ 2))
  have hm := (hY.hasSum.mul_left M).add (hD.hasSum.mul_left B)
  refine hasSum_le ?_ hsum hm
  intro k
  by_cases hk : radius k ≤ 1
  · simp [amplitude, cap_zero hk]
  calc
    _ ≤ amplitude N a k ^ 2 * (M + B * radius k ^ β) :=
      mul_le_mul_of_nonneg_left (hg _ (le_of_not_ge hk)) (sq_nonneg _)
    _ = _ := by unfold amplitude; ring

end DSQG.Endpoint.FluxData
