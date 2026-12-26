/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinODE
public import Sqg.Barrier

/-!
# A time-dependent Wiener estimate for the Galerkin equation

At contact the directions of the complex coefficients are frozen. The
resulting supporting functional is differentiable even at coefficients
which vanish, and its value at contact equals the weighted norm.
The sign in the sum of the two input multipliers is retained.
-/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic
open Set GalerkinODE Filter Topology

/-- A supporting minorant at each contact suffices for the barrier. -/
private theorem supporting_barrier {E : ℝ → ℝ} {S B : ℝ} (hS : 0 < S)
    (hc : ContinuousOn E (Icc 0 S)) (h₀ : E 0 < B)
    (hd : ∀ t ∈ Ioo 0 S, E t = B → ∃ (Z : ℝ → ℝ) (d : ℝ),
      HasDerivAt Z d t ∧ d < 0 ∧ Z t = B ∧ ∀ s ∈ Icc 0 S, Z s ≤ E s) :
    E S ≤ B := by
  by_contra! he
  obtain ⟨u, hu, hEu⟩ := intermediate_value_Ioo hS.le hc (show B ∈ Ioo (E 0) (E S) from ⟨h₀, he⟩)
  have hclosed : IsClosed {r | r ∈ Icc 0 S ∧ B ≤ E r} :=
    isClosed_Icc.isClosed_le continuousOn_const hc
  let A := {r | r ∈ Icc 0 S ∧ B ≤ E r}
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
  obtain ⟨t, ht, hmin⟩ := hk.exists_isLeast ⟨u, Ioo_subset_Icc_self hu, hEu.ge⟩
  have htu : t ≤ u := hmin ⟨Ioo_subset_Icc_self hu, hEu.ge⟩
  have ht0 : 0 < t := ht.1.1.lt_of_ne (by
    intro h
    exact h₀.not_ge (h.symm ▸ ht.2))
  have htS := htu.trans_lt hu.2
  have hEt : E t = B := by
    apply le_antisymm _ ht.2
    by_contra! hgt
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo ht0.le
      (hc.mono (Icc_subset_Icc_right htS.le)) (show B ∈ Ioo (E 0) (E t) from ⟨h₀, hgt⟩)
    exact hv.2.not_ge (hmin ⟨⟨hv.1.le, (hv.2.trans htS).le⟩, hv'.ge⟩)
  obtain ⟨Z, d, hder, hd0, hZt, hZ⟩ := hd t ⟨ht0, htS⟩ hEt
  have hs := (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually
    (eventually_lt_nhds hd0)
  have hi : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo 0 t := Ioo_mem_nhdsLT ht0
  obtain ⟨r, hr, hsl⟩ := (hi.and hs).exists
  have hrS : r ∈ Icc 0 S := ⟨hr.1.le, (hr.2.trans htS).le⟩
  have hrB : E r ≤ B := le_of_not_gt fun h => hr.2.not_ge (hmin ⟨hrS, h.le⟩)
  change slope Z t r < 0 at hsl
  rw [slope_def_field, hZt] at hsl
  exact hsl.not_ge
    (div_nonneg_of_nonpos (sub_nonpos.mpr ((hZ r hrS).trans hrB)) (sub_nonpos.mpr hr.2.le))

private def direction (x : ℂ) : ℂ := ‖x‖⁻¹ • x

private theorem direction_contact (x : ℂ) : inner ℝ (direction x) x = ‖x‖ := by
  rw [direction, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
  by_cases h : x = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

private theorem direction_le (x y : ℂ) : inner ℝ (direction x) y ≤ ‖y‖ := by
  refine (real_inner_le_norm _ _).trans ?_
  by_cases h : x = 0
  · simp [direction, h]
  · rw [direction, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

private def branch (a : Field) (k p q : Mode) : ℂ :=
  if p + q = k then (coupling p q : ℂ) * a p * a q else 0

private def combined (a : Field) (k p q : Mode) : ℂ :=
  if p + q = k then ((coupling p q + coupling q p : ℝ) : ℂ) * a p * a q else 0

private theorem branch_sum {n : ℕ} {a : Field} (ha : cut n a = a) (k p : Mode) :
    ∑ q ∈ box n, branch a k p q = interaction a a k p := by
  have he (q : Mode) : p + q = k ↔ q = k - p := by
    rw [eq_sub_iff_add_eq, add_comm p q]
  simp only [branch, he, Finset.sum_ite_eq', interaction]
  split
  · rfl
  · rename_i h
    simp [outside_zero ha h]

private theorem combined_sum {n : ℕ} {a : Field} (ha : cut n a = a) (k : Mode) :
    ∑ p ∈ box n, ∑ q ∈ box n, combined a k p q = (2 : ℂ) * adv a a k := by
  have hd (p q : Mode) : combined a k p q = branch a k p q + branch a k q p := by
    simp only [combined, branch, add_comm q p]
    split
    · rw [Complex.ofReal_add]
      ring
    · ring
  have h : (∑ p ∈ box n, ∑ q ∈ box n, branch a k p q) = adv a a k := by
    simp_rw [branch_sum ha]
    exact (adv_box ha k).symm
  have h' : (∑ p ∈ box n, ∑ q ∈ box n, branch a k q p) = adv a a k := by
    rw [Finset.sum_comm]
    exact h
  simp_rw [hd, Finset.sum_add_distrib]
  rw [h, h', two_mul]

private theorem combined_bound {n : ℕ} {a : Field} (ha : cut n a = a) (k : Mode) :
    2 * ‖adv a a k‖ ≤ ∑ p ∈ box n, ∑ q ∈ box n, ‖combined a k p q‖ := by
  calc
    _ = ‖(2 : ℂ) * adv a a k‖ := by rw [norm_mul]; norm_num
    _ = ‖∑ p ∈ box n, ∑ q ∈ box n, combined a k p q‖ := by rw [combined_sum ha]
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)

/-- Summation of the symmetrized advection at a contact time. -/
private theorem adv_at_contact {n : ℕ} {a : Field} {B : ℝ} {W D : Mode → ℝ}
    (ha : cut n a = a) (hB : 0 < B) (hw : ∀ k, 0 < W k) (hd : ∀ k, 0 < D k)
    (hpq : ∀ p q, a p ≠ 0 → a q ≠ 0 →
      B * W (p+q) * |coupling p q + coupling q p| ≤ (D p + D q) * W p * W q)
    (hc : (∑ k ∈ box n, W k * ‖a k‖) = B) :
    (∑ k ∈ box n, W k * ‖adv a a k‖) ≤ ∑ k ∈ box n, D k * (W k * ‖a k‖) := by
  let X (p : Mode) := W p * ‖a p‖
  have hx (p : Mode) : 0 ≤ X p := mul_nonneg (hw p).le (norm_nonneg _)
  have hs (p q : Mode) :
      (∑ k ∈ box n, B * W k * ‖combined a k p q‖) ≤
        D p * X p * X q + X p * (D q * X q) := by
    have hb : 0 ≤ D p * X p * X q + X p * (D q * X q) :=
      add_nonneg (mul_nonneg (mul_nonneg (hd p).le (hx p)) (hx q))
        (mul_nonneg (hx p) (mul_nonneg (hd q).le (hx q)))
    by_cases h : p + q ∈ box n
    · rw [Finset.sum_eq_single_of_mem (p + q) h (by
        intro k _ hk
        simp [combined, Ne.symm hk])]
      by_cases hp : a p = 0
      · simpa [combined, hp] using hb
      by_cases hq : a q = 0
      · simpa [combined, hq] using hb
      rw [combined, ite_eq_left rfl, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = B * W (p+q) * |coupling p q + coupling q p| * (‖a p‖ * ‖a q‖) := by ring
        _ ≤ (D p + D q) * W p * W q * (‖a p‖ * ‖a q‖) :=
          mul_le_mul_of_nonneg_right (hpq p q hp hq) (by positivity)
        _ = _ := by unfold X; ring
    · rw [Finset.sum_eq_zero (by
        intro k hk
        have hne : p + q ≠ k := by rintro rfl; contradiction
        simp [combined, hne])]
      exact hb
  have he : (∑ k ∈ box n, X k) = B := hc
  apply le_of_mul_le_mul_left _ (show 0 < 2 * B by positivity)
  calc
    _ = ∑ k ∈ box n, B * W k * (2 * ‖adv a a k‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ k ∈ box n, ∑ p ∈ box n, ∑ q ∈ box n, B * W k * ‖combined a k p q‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa only [Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (combined_bound ha k) (mul_pos hB (hw k)).le
    _ = ∑ p ∈ box n, ∑ q ∈ box n, ∑ k ∈ box n, B * W k * ‖combined a k p q‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ p ∈ box n, ∑ q ∈ box n, (D p * X p * X q + X p * (D q * X q)) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hs p q
    _ = 2 * B * ∑ p ∈ box n, D p * X p := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [he]
      ring

private theorem rate_pos_at_contact {n : ℕ} {a : Field} {B : ℝ} {W D : Mode → ℝ}
    (hB : 0 < B) (hw : ∀ k, 0 < W k) (hd : ∀ k, 0 < D k)
    (hc : (∑ k ∈ box n, W k * ‖a k‖) = B) :
    0 < ∑ k ∈ box n, D k * (W k * ‖a k‖) := by
  have h (k : Mode) (_ : k ∈ box n) : 0 ≤ D k * (W k * ‖a k‖) :=
    mul_nonneg (hd k).le (mul_nonneg (hw k).le (norm_nonneg _))
  by_contra! he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg h).mp
    (le_antisymm he (Finset.sum_nonneg h))
  have : (∑ k ∈ box n, W k * ‖a k‖) = 0 :=
    Finset.sum_eq_zero fun k hk => (mul_eq_zero.mp (hz k hk)).resolve_left (hd k).ne'
  exact hB.ne (this.symm.trans hc)

private theorem supported_derivative {t : ℝ} {g : ℝ → ℂ} {w : ℝ → ℝ}
    {z : ℂ} {r D v : ℝ} (hg : HasDerivAt g (z - (r : ℂ) * g t) t)
    (hw : HasDerivAt w v t) (hp : 0 < w t) (hv : v ≤ (r - 2 * D) * w t) :
    HasDerivAt (fun s => w s * inner ℝ (direction (g t)) (g s))
        (v * ‖g t‖ + w t * (inner ℝ (direction (g t)) z - r * ‖g t‖)) t ∧
    v * ‖g t‖ + w t * (inner ℝ (direction (g t)) z - r * ‖g t‖) ≤
        w t * ‖z‖ - 2 * (D * (w t * ‖g t‖)) := by
  constructor
  · have hd := (hasDerivAt_const t (direction (g t))).inner ℝ hg
    rw [inner_zero_left, add_zero, inner_sub_right, ← Complex.real_smul,
        real_inner_smul_right, direction_contact] at hd
    simpa only [direction_contact] using hw.fun_mul hd
  · calc
      _ ≤ (r - 2 * D) * w t * ‖g t‖ + w t * (‖z‖ - r * ‖g t‖) :=
        add_le_add (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (sub_le_sub (direction_le (g t) z) le_rfl) hp.le)
      _ = _ := by ring

/-- In a finite Fourier box, an input-pair bound at the proposed contact
level and a differential inequality on the weights propagate the Wiener
bound up to the entire closed time interval. -/
theorem wiener {β ν S B : ℝ} {a : Field} {n : ℕ} {f : History}
    (hf : Galerkin β ν a n f S) (hB : 0 < B) (W D : ℝ → Mode → ℝ)
    (hw : ∀ t ∈ Icc 0 S, ∀ k, 0 < W t k) (hd : ∀ t ∈ Icc 0 S, ∀ k, 0 < D t k)
    (hw' : ∀ t ∈ Icc 0 S, ∀ k, ∃ v, HasDerivAt (fun s => W s k) v t ∧
      v ≤ (decayRate β ν k - 2 * D t k) * W t k)
    (hpq : ∀ t ∈ Icc 0 S, ∀ p q, f t p ≠ 0 → f t q ≠ 0 →
      B * W t (p+q) * |coupling p q + coupling q p| ≤
        (D t p + D t q) * W t p * W t q)
    (hi : (∑ k ∈ box n, W 0 k * ‖f 0 k‖) < B) :
    ∀ t ∈ Icc 0 S, (∑ k ∈ box n, W t k * ‖f t k‖) ≤ B := by
  let E (t : ℝ) := ∑ k ∈ box n, W t k * ‖f t k‖
  have hc : ContinuousOn E (Icc 0 S) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    intro s hs
    obtain ⟨v, hv, _⟩ := hw' s hs k
    exact hv.continuousAt.continuousWithinAt.mul (hf.ode s hs k).continuousWithinAt.norm
  intro s hs
  rcases hs.1.eq_or_lt with h|h
  · subst s
    exact hi.le
  refine supporting_barrier (E := E) h (hc.mono (Icc_subset_Icc_right hs.2)) hi ?_
  intro t ht htB
  have hts : t < S := ht.2.trans_le hs.2
  have ht' : t ∈ Icc 0 S := ⟨ht.1.le, hts.le⟩
  choose v hv hv' using hw' t ht'
  let Z (k : Mode) (u : ℝ) := W u k * inner ℝ (direction (f t k)) (f u k)
  let V (k : Mode) := v k * ‖f t k‖ + W t k *
    (inner ℝ (direction (f t k)) (adv (f t) (f t) k) - decayRate β ν k * ‖f t k‖)
  have hZ (k : Mode) (hk : k ∈ box n) : HasDerivAt (Z k) (V k) t ∧
      V k ≤ W t k * ‖adv (f t) (f t) k‖ - 2 * (D t k * (W t k * ‖f t k‖)) := by
    have hode := (hf.ode t ht' k).hasDerivAt (Icc_mem_nhds ht.1 hts)
    rw [cut, ite_eq_left (mem_box.mp hk), rhs] at hode
    exact supported_derivative hode (hv k) (hw t ht' k) (hv' k)
  refine ⟨fun u => ∑ k ∈ box n, Z k u, ∑ k ∈ box n, V k,
    HasDerivAt.fun_sum (A := Z) fun k hk => (hZ k hk).1, ?_, ?_, ?_⟩
  · have ha := adv_at_contact (hf.support t ht') hB (hw t ht') (hd t ht') (hpq t ht') htB
    have hp := rate_pos_at_contact (a := f t) (n := n) hB (hw t ht') (hd t ht') htB
    refine lt_of_le_of_lt (Finset.sum_le_sum fun k hk => (hZ k hk).2) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [ha, hp]
  · simpa only [Z, direction_contact] using htB
  · intro u hu
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (direction_le (f t k) (f u k))
        (hw u (Icc_subset_Icc_right hs.2 hu) k).le

end DSQG.Anisotropic
