/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Geometry

/-!
# Energy balances for truncated moments

The cap vanishes on the first shell. The lattice gap controls the rest of the
spectrum by the difference of the two quadratic invariants. The final bound
recovers a full Sobolev estimate from all the dyadic truncations.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint

theorem Y_nonneg (N : ℝ) (a : Field) : 0 ≤ Y N a :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem D_nonneg (β N : ℝ) (a : Field) : 0 ≤ D β N a :=
  tsum_nonneg fun _ => mul_nonneg (mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (radius_nonneg _) _)) (sq_nonneg _)

private theorem cap_squared_bound (N : ℝ) (k : Mode) :
    |cap N k ^ 2| ≤ weight 10 k := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (cap_nonneg _ _) (cap_le N k) 2).trans
    ((le_abs_self _).trans (weight_square 5 k))

theorem Y_series {a : Field} (ha : Rapid a) (N : ℝ) :
    Summable (fun k => cap N k ^ 2 * ‖a k‖^2) :=
  ha.energy_series (w := fun k => cap N k ^ 2) (cap_squared_bound N)

theorem D_series {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) {a : Field} (ha : Rapid a) (N : ℝ) :
    Summable (fun k => cap N k ^ 2 * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (w := fun k => cap N k ^ 2) (cap_squared_bound N)

theorem Y_le_sob {a : Field} (ha : Rapid a) (N : ℝ) : Y N a ≤ sob 5 a := by
  have hs := ha.energy_series (w := fun k => weight 5 k ^ 2) (weight_square 5)
  exact (Y_series ha N).tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cap_nonneg _ _) (cap_le N k) 2)
      (sq_nonneg _)) hs

private theorem gap {k : Mode} (hk : 1 < radius k) : 1 ≤ 4 * (1 - (radius k)⁻¹) := by
  have h₁ : 1 < radius k ^ 2 := by nlinarith
  rw [radius_sq] at h₁
  have hi : (1 : ℤ) < k.1 ^ 2 + k.2 ^ 2 := by exact_mod_cast h₁
  have h₂ : 2 ≤ radius k ^ 2 := by
    rw [radius_sq]
    exact_mod_cast (show (2 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 by omega)
  have hr : 4/3 ≤ radius k :=
    le_of_sq_le_sq (by linarith only [h₂]) (radius_nonneg _)
  have he := inv_anti₀ (by norm_num : (0 : ℝ) < 4/3) hr
  norm_num at he
  linarith only [he]

private theorem cap_excess_mode {N : ℝ} (hN : 1 ≤ N) (k : Mode) :
    cap N k ^ 2 ≤ 4 * N^10 * (1 - (radius k)⁻¹) := by
  have hn := pow_nonneg (zero_le_one.trans hN) 10
  rcases le_or_gt (radius k) 1 with hk | hk
  · have he : cap N k = 0 := by
      simp [cap, max_eq_left ((min_le_left (radius k) N).trans hk)]
    rw [he, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) hn) (sub_nonneg.mpr (inv_radius_le k))
  calc
    _ ≤ (N^5)^2 := pow_le_pow_left₀ (cap_nonneg _ _) (cap_le_scale hN k) 2
    _ = N^10 * 1 := by ring
    _ ≤ N^10 * (4 * (1 - (radius k)⁻¹)) := mul_le_mul_of_nonneg_left (gap hk) hn
    _ = _ := by ring

theorem Y_le_excess {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    Y N a ≤ 4 * N^10 * excess a := by
  have hm := ha.energy_series (w := fun _ => 1) (m := 0) (by simp [weight])
  have hh := ha.energy_series (w := fun k => (radius k)⁻¹) (m := 0)
    (fun k => by simpa [weight] using inv_radius_abs_le k)
  refine hasSum_le (fun k => ?_) (Y_series ha N).hasSum
    ((hm.hasSum.sub hh.hasSum).mul_left (4 * N^10))
  exact (mul_le_mul_of_nonneg_right (cap_excess_mode hN k) (sq_nonneg ‖a k‖)).trans_eq (by ring)

theorem Y_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (N : ℝ) :
    ContinuousOn (fun s => Y N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (w := fun k => cap N k ^ 2) (cap_squared_bound N)

theorem Y_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (N : ℝ) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Y N (f s)) (2 * (flux N (f t) - ν * D β N (f t))) t :=
  hf.weighted_deriv hb hu (w := fun k => cap N k ^ 2) (cap_squared_bound N) ht

private theorem cap_loss_mode {β R N : ℝ} (hb : 0 < β) (hR : 1 ≤ R) (hle : R ≤ N) (k : Mode) :
    R ^ β * (cap N k ^ 2 - cap R k ^ 2) ≤ cap N k ^ 2 * radius k ^ β := by
  have hR₀ := zero_le_one.trans hR
  rcases le_total (radius k) R with hk | hk
  · have he : cap N k = cap R k := by
      rw [cap, cap, min_eq_left hk, min_eq_left (hk.trans hle)]
    rw [he, sub_self, mul_zero]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg _) _)
  calc
    _ ≤ R ^ β * cap N k ^ 2 := mul_le_mul_of_nonneg_left
      (sub_le_self _ (sq_nonneg _)) (Real.rpow_nonneg hR₀ _)
    _ ≤ radius k ^ β * cap N k ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR₀ hk hb.le) (sq_nonneg _)
    _ = _ := mul_comm _ _

theorem D_lower_of_le {β R N : ℝ} {a : Field} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hR : 1 ≤ R) (hle : R ≤ N) : R^β * (Y N a - Y R a) ≤ D β N a := by
  refine hasSum_le (fun k => ?_)
    (((Y_series ha N).hasSum.sub (Y_series ha R).hasSum).mul_left (R^β))
    (D_series hb hu ha N).hasSum
  rw [← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap_loss_mode hb hR hle k) (sq_nonneg _)

theorem D_lower {β R : ℝ} {a : Field} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hR : 1 ≤ R) : R^β * (Y (2*R) a - Y R a) ≤ D β (2*R) a :=
  D_lower_of_le ha hb hu hR (by linarith)

private theorem finite_weight_bound {N : ℝ} {k : Mode} (hk : radius k ≤ N) :
    weight 5 k ^ 2 ≤ 4096 * (1 + cap N k ^ 2) := by
  have ht : 1 + radius k ≤ 2 * max 1 (radius k) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h₀ := add_nonneg zero_le_one (radius_nonneg k)
  have h₂ := pow_le_pow_left₀ (pow_nonneg h₀ 5) (pow_le_pow_left₀ h₀ ht 5) 2
  have hx (x : ℝ) : ((2:ℝ)^5 * x)^2 ≤ 4096 * (1 + (x-1)^2) := by
    linarith only [sq_nonneg (x - 2), sq_nonneg (x - 1)]
  rw [cap, min_eq_left hk]
  rw [mul_pow] at h₂
  exact h₂.trans (hx _)

/-- A finite set fits inside some dyadic radius, including the empty set.
Only the common estimate for the caps is used to pass to the whole series. -/
theorem sob_of_caps {a : Field} (ha : Datum a) {K : ℝ} (h : ∀ j : ℕ, Y (scale j) a ≤ K) :
    sob 5 a ≤ 4096 * (mass a + K) := by
  have hs := ha.2.energy_series (w := fun k => weight 5 k ^ 2) (weight_square 5)
  have hm := ha.2.energy_series (w := fun _ => 1) (m := 0) (by simp [weight])
  apply hs.tsum_le_of_sum_le
  intro s
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ k ∈ s, radius k) one_lt_two
  have hfit (k : Mode) (hk : k ∈ s) : radius k ≤ scale j :=
    (Finset.single_le_sum (fun i _ => radius_nonneg i) hk).trans hj.le
  calc
    _ ≤ ∑ k ∈ s, 4096 * (1 * ‖a k‖^2 + cap (scale j) k ^ 2 * ‖a k‖^2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact (mul_le_mul_of_nonneg_right (finite_weight_bound (hfit k hk)) (sq_nonneg ‖a k‖))
        |>.trans_eq (by ring)
    _ = 4096 * ((∑ k ∈ s, 1 * ‖a k‖^2) +
        ∑ k ∈ s, cap (scale j) k ^ 2 * ‖a k‖^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine add_le_add (hm.sum_le_tsum s (fun i _ => ?_)) ?_
      · exact mul_nonneg zero_le_one (sq_nonneg _)
      · exact ((Y_series ha.2 (scale j)).sum_le_tsum s
          (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (h j)

end DSQG.Endpoint
