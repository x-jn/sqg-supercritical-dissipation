/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Defs

/-!
# Summation for the flat shear weight

The one-dimensional comparison uses the tail primitive of max(1,x)⁻².
Its drop controls the right endpoint of each interval, including the one
crossing x = 1. The horizontal segment of unit weight gives the matching
lower order in h.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear

private def primitive (x : ℝ) : ℝ := (max 1 x)⁻¹ + (max 1 x - x)

private lemma primitive_nonneg (x : ℝ) : 0 ≤ primitive x :=
  add_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _)))
    (sub_nonneg.mpr (le_max_right _ _))

private lemma primitive_drop {x y : ℝ} (hxy : x ≤ y) :
    (y - x) * (max 1 y ^ 2)⁻¹ ≤ primitive x - primitive y := by
  let a := max 1 x
  let b := max 1 y
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hab : a ≤ b := max_le_max le_rfl hxy
  have hgap : 0 ≤ (a - x) - (b - y) := by
    have hx : x ≤ a := le_max_right _ _
    have h : b ≤ a + (y - x) := max_le (by linarith) (by linarith)
    linarith
  have hprod : a * b ≤ b^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hab hb'.le
  have hid : (b - a) * (a * b)⁻¹ = a⁻¹ - b⁻¹ := by
    rw [inv_sub_inv ha'.ne' hb'.ne', div_eq_mul_inv]
  change (y - x) * (b^2)⁻¹ ≤ (a⁻¹ + (a-x)) - (b⁻¹ + (b-y))
  calc
    _ = (b - a) * (b^2)⁻¹ + ((a-x) - (b-y)) * (b^2)⁻¹ := by ring
    _ ≤ (b - a) * (a * b)⁻¹ + ((a-x) - (b-y)) :=
      add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hprod) (sub_nonneg.mpr hab))
        (mul_le_of_le_one_right hgap (inv_le_one_of_one_le₀ (one_le_pow₀ hb)))
    _ = _ := by rw [hid]; ring

private def axis (h : ℝ) (z : ℤ) : ℝ := (max 1 (h * |(z:ℝ)|) ^ 2)⁻¹

private lemma axis_nonneg (h : ℝ) : 0 ≤ axis h :=
  fun _ => inv_nonneg.mpr (sq_nonneg _)

private lemma axis_sum {h : ℝ} (hh : 0 < h) :
    Summable (axis h) ∧ (∑' z : ℤ, axis h z) ≤ 1 + 4/h := by
  let f (n : ℕ) := axis h (n : ℤ)
  let P (n : ℕ) := primitive (h * (n : ℝ))
  have step (n : ℕ) : f (n+1) ≤ (P n - P (n+1)) / h := by
    rw [le_div_iff₀ hh, mul_comm]
    have hd := primitive_drop (show h * (n : ℝ) ≤ h * ((n : ℝ) + 1) by linarith)
    rw [show h * ((n : ℝ) + 1) - h * (n : ℝ) = h by ring] at hd
    simpa only [f, P, axis, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)] using hd
  have htail (m : ℕ) : ∑ n ∈ Finset.range m, f (n+1) ≤ 2 / h := by
    calc
      _ ≤ ∑ n ∈ Finset.range m, (P n - P (n+1)) / h :=
        Finset.sum_le_sum (fun n _ => step n)
      _ = (P 0 - P m) / h := by rw [← Finset.sum_div, Finset.sum_range_sub']
      _ ≤ _ := div_le_div_of_nonneg_right
        ((sub_le_self _ (primitive_nonneg _)).trans_eq (by norm_num [P, primitive])) hh.le
  have hs : Summable (fun n => f (n+1)) :=
    summable_of_sum_range_le (fun _ => axis_nonneg h _) htail
  have hb := hs.tsum_le_of_sum_range_le htail
  have hs₁ : Summable f := (summable_nat_add_iff 1).mp hs
  have hn (n : ℕ) : axis h (-(n+1 : ℤ)) = f (n+1) := by
    simp only [f, axis, Int.cast_neg, abs_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  have hs₂ : Summable (fun n : ℕ => axis h (-(n+1 : ℤ))) :=
    hs.congr (fun n => (hn n).symm)
  refine ⟨Summable.of_nat_of_neg_add_one hs₁ hs₂, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := axis h) hs₁ hs₂, tsum_congr hn]
  change (∑' n, f n) + (∑' n, f (n+1)) ≤ _
  rw [hs₁.tsum_eq_zero_add]
  have hz : f 0 = 1 := by norm_num [f, axis]
  rw [div_eq_mul_inv] at hb ⊢
  linarith only [hb, hz]

private lemma separable (h : ℝ) (k : Mode) :
    (rho h k ^ 4)⁻¹ ≤ axis h k.1 * axis 1 k.2 := by
  have hx : max 1 (h * |(k.1:ℝ)|) ≤ rho h k := max_le_max le_rfl (le_max_left _ _)
  have hy : max 1 |(k.2:ℝ)| ≤ rho h k := max_le_max le_rfl (le_max_right _ _)
  have h₁ : 0 < max 1 (h * |(k.1:ℝ)|) := zero_lt_one.trans_le (le_max_left _ _)
  have h₂ : 0 < max 1 |(k.2:ℝ)| := zero_lt_one.trans_le (le_max_left _ _)
  rw [axis, axis, one_mul, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact (mul_le_mul (pow_le_pow_left₀ h₁.le hx 2) (pow_le_pow_left₀ h₂.le hy 2)
    (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

private lemma horizontal {h : ℝ} (hh : 0 < h)
    (hs : Summable (fun k => (rho h k ^ 4)⁻¹)) :
    1 / h < ∑' k, (rho h k ^ 4)⁻¹ := by
  let n := ⌊1/h⌋
  let I := Finset.Icc (0 : ℤ) n
  let S : Finset Mode := I ×ˢ {0}
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (by positivity)
  have hc : (I.card : ℝ) = (n : ℝ) + 1 := by
    have hi : (I.card : ℤ) = n + 1 - 0 := Int.card_Icc_of_le 0 n (by omega)
    rw [sub_zero] at hi
    exact_mod_cast hi
  have hunit (k : Mode) (hk : k ∈ S) : rho h k = 1 := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hk
    have hx' := Finset.mem_Icc.mp hx
    have h₀ : 0 ≤ (k.1 : ℝ) := by exact_mod_cast hx'.1
    have h₁ : (k.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx'.2
    have h₂ : (k.1 : ℝ) ≤ 1/h := h₁.trans (Int.floor_le _)
    rw [rho, Finset.mem_singleton.mp hy, Int.cast_zero, abs_zero, abs_of_nonneg h₀]
    exact max_eq_left (max_le ((le_div_iff₀' hh).mp h₂) zero_le_one)
  calc
    _ < (n : ℝ) + 1 := Int.lt_floor_add_one _
    _ = ∑ _k ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, show S.card = I.card by simp [S], hc]
    _ = ∑ k ∈ S, (rho h k ^ 4)⁻¹ :=
      Finset.sum_congr rfl (fun k hk => by rw [hunit _ hk]; norm_num)
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => by positivity)

/-- The inverse fourth moment has order h⁻¹ as the shear weight flattens. -/
theorem Lattice.bounds {h : ℝ} (hh : 0 < h) :
    Summable (fun p => (rho h p ^ 4)⁻¹) ∧
      1 / h < (∑' p, (rho h p ^ 4)⁻¹) ∧ (∑' p, (rho h p ^ 4)⁻¹) ≤ (1 + 4/h) * 5 := by
  obtain ⟨hs, hb⟩ := axis_sum hh
  obtain ⟨hs', hb'⟩ := axis_sum (show (0:ℝ) < 1 by norm_num)
  have hp := hs.mul_of_nonneg hs' (axis_nonneg h) (axis_nonneg 1)
  have hu : Summable (fun p => (rho h p ^ 4)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (separable h) hp
  refine ⟨hu, horizontal hh hu, (hu.tsum_le_tsum (separable h) hp).trans ?_⟩
  rw [← hs.tsum_mul_tsum hs' hp]
  exact mul_le_mul hb (hb'.trans (by norm_num)) (tsum_nonneg (axis_nonneg 1)) (by positivity)

theorem lattice {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/4) :
    Summable (fun p => (rho h p ^ 4)⁻¹) ∧ (∑' p, (rho h p ^ 4)⁻¹) ≤ 1024 / h := by
  obtain ⟨hs, _, hb⟩ := Lattice.bounds hh
  refine ⟨hs, hb.trans ?_⟩
  rw [le_div_iff₀ hh, mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hh.ne']
  linarith

end DSQG.Shear
