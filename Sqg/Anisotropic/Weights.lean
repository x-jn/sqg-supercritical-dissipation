/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# A moving Fourier weight with an increasing coefficient at nonzero vertical modes

Write P for ν L^β. The analytic width drops with derivative
−P (exp(−Pt/4) + 1/L) / 64. On a nonzero vertical mode of the
sublattice the growth of the prefactor uses at most one quarter of
the damping. At the last time the growth pays for all five physical
derivatives and a further factor L.
-/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic
open Set
namespace Weights
variable {L : ℕ} {P t β ν : ℝ}

theorem large (hL : 2 ≤ L) : 1 < (L : ℝ) := by exact_mod_cast hL
theorem pos (hL : 2 ≤ L) : 0 < (L : ℝ) := zero_lt_one.trans (large hL)

theorem speed_pos (hL : 2 ≤ L) (hn : 0 < ν) (β : ℝ) : 0 < speed β ν L := by
  have := pos hL
  unfold speed
  positivity

theorem finish_pos (hL : 2 ≤ L) (hp : 0 < P) : 0 < finish L P :=
  div_pos (mul_pos (by norm_num) (Real.log_pos (large hL))) hp

theorem w1 (L : ℕ) (k : Mode) : 1 ≤ width L k := by
  unfold width
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem wp (L : ℕ) (k : Mode) : 0 < width L k := zero_lt_one.trans_le (w1 L k)

theorem wadd (L : ℕ) (p q : Mode) :
    width L (p + q) ≤ width L p + width L q := by
  unfold width
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  have h := div_le_div_of_nonneg_right
    (abs_add_le (p.2 : ℝ) q.2) (Nat.cast_nonneg (α := ℝ) L)
  rw [add_div] at h
  linarith only [h, abs_add_le (p.1 : ℝ) q.1]

theorem basic_length (k : Mode) :
    radius k ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [radius_sq, add_sq, sq_abs, sq_abs]
  linarith only [mul_nonneg (abs_nonneg (k.1 : ℝ)) (abs_nonneg (k.2 : ℝ))]


theorem length_le (hL : 2 ≤ L) (k : Mode) :
    1 + radius k ≤ L * width L k := by
  have hl := large hL
  have hl' := pos hL
  unfold width
  rw [mul_add, mul_div_cancel₀ _ hl'.ne']
  nlinarith only [basic_length k, hl, abs_nonneg (k.1 : ℝ)]

theorem mean_length {k : Mode} (hk : k.2 = 0) : 1 + radius k ≤ width L k := by
  have h := basic_length k
  simp [hk] at h
  simpa [width, hk] using add_le_add_right h (1 : ℝ)

theorem bp (P t : ℝ) : 0 < boost P t := Real.exp_pos _

theorem b1 (hp : 0 < P) (ht : 0 ≤ t) : 1 ≤ boost P t :=
  Real.one_le_exp (by positivity)

theorem boost_finish (hL : 2 ≤ L) (hp : 0 < P) :
    boost P (finish L P) = (L : ℝ)^6 := by
  have ht : P * finish L P / 4 = ((6 : ℕ) : ℝ) * Real.log (L : ℝ) := by
    unfold finish
    field_simp
    ring
  rw [boost, ht, Real.exp_natCast_mul, Real.exp_log (pos hL)]

theorem strip_lower (hL : 2 ≤ L) (hp : 0 < P) (ht : t ≤ finish L P) :
    1 / 2 ≤ strip L P t := by
  have hl := pos hL
  have ht' : P * t ≤ 24 * Real.log (L : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp ht
  have h : P * t / (64 * (L : ℝ)) ≤ 3 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht', Real.log_le_sub_one_of_pos hl]
  unfold strip
  linarith only [h, Real.exp_pos (-(P*t/4))]

theorem init (L : ℕ) (P : ℝ) (k : Mode) : cost L P 0 k = seed L k := by
  simp [cost, seed, boost, strip]

theorem fp (L : ℕ) {u : ℝ} (hu : 0 < u) (k : Mode) : 0 < factor L u k := by
  have := wp L k
  unfold factor
  split <;> positivity

theorem cost_pos (L : ℕ) (P t : ℝ) (k : Mode) : 0 < cost L P t k :=
  mul_pos (fp _ (bp _ _) _) (Real.exp_pos _)

theorem loss_pos (L : ℕ) (hp : 0 < P) (t : ℝ) (k : Mode) : 0 < loss L P t k := by
  have hb := bp P t
  have hw := wp L k
  unfold loss
  positivity

theorem seed_pos (L : ℕ) (k : Mode) : 0 < seed L k :=
  mul_pos (fp _ one_pos _) (Real.exp_pos _)

theorem factor_le_cost (hL : 2 ≤ L) (hp : 0 < P) (ht : t ≤ finish L P) (k : Mode) :
    factor L (boost P t) k ≤ cost L P t k := by
  unfold cost
  exact le_mul_of_one_le_right (fp _ (bp _ _) _).le
    (Real.one_le_exp (mul_nonneg (le_trans (by norm_num) (strip_lower hL hp ht)) (wp _ _).le))


theorem low (hL : 2 ≤ L) (hp : 0 < P) (ht : t ≤ finish L P) (k : Mode) :
    weight 3 k ≤ (L : ℝ)^3 * cost L P t k := by
  have hw := w1 L k
  have hw' := wp L k
  have hb := bp P t
  have hr := radius_nonneg k
  have hfd : width L k ^ 6 ≤ factor L (boost P t) k := by
    rw [factor]
    split
    · calc
        _ = width L k ^ 2 * width L k ^ 4 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
    · calc
        _ = width L k * width L k ^ 5 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hb.le
  calc
    _ ≤ ((L : ℝ) * width L k)^3 := pow_le_pow_left₀ (by positivity) (length_le hL k) 3
    _ = (L : ℝ)^3 * (width L k)^3 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hw (by decide : 3 ≤ 6)).trans
      (hfd.trans (factor_le_cost hL hp ht k))) (by positivity)

theorem last (hL : 2 ≤ L) (hp : 0 < P) (k : Mode) :
    (L : ℝ) * weight 5 k ≤ cost L P (finish L P) k := by
  apply le_trans _ (factor_le_cost hL hp le_rfl k)
  have hr := radius_nonneg k
  have hw := wp L k
  rw [boost_finish hL hp, factor, weight]
  split
  next hk =>
    calc
      _ ≤ (L : ℝ) * width L k ^ 5 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mean_length hk) 5) (by positivity)
      _ = ((L : ℝ) * width L k) * width L k ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg ((L : ℝ) - width L k), mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hw.le]) (by positivity)
  next =>
    calc
      _ ≤ (L : ℝ) * ((L : ℝ) * width L k)^5 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (length_le hL k) 5) (by positivity)
      _ = (L : ℝ)^6 * width L k ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hw.le) (by positivity)

theorem combined (hL : 2 ≤ L) (hp : 0 < P) (ht : t ≤ finish L P) (p q : Mode) :
    Real.exp (strip L P t * width L (p + q)) ≤
      Real.exp (strip L P t * width L p) * Real.exp (strip L P t * width L q) := by
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (wadd L p q)
    (le_trans (by norm_num) (strip_lower hL hp ht)))

theorem boost_deriv (P t : ℝ) : HasDerivAt (boost P) (boost P t * (P/4)) t := by
  unfold boost
  simpa only [mul_one] using
    (((hasDerivAt_id' t).const_mul P).div_const 4).exp

theorem strip_deriv (L : ℕ) (P t : ℝ) :
    HasDerivAt (strip L P) (-(P/64) * ((boost P t)⁻¹ + (L : ℝ)⁻¹)) t := by
  have h := (((((((hasDerivAt_id' t).const_mul P).div_const 4).neg.exp).sub_const 1).div_const 16).const_add 1).sub
    (((hasDerivAt_id' t).const_mul P).div_const (64 * (L : ℝ)))
  have h' : HasDerivAt (strip L P)
      (Real.exp (-(P*t/4)) * -(P*1/4) / 16 - P*1/(64*(L:ℝ))) t := h
  convert h' using 1
  unfold boost
  simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring


private theorem prefactor_deriv (hL : 2 ≤ L) (hb : 0 < β) (hn : 0 < ν)
    (k : Mode) (hk : k.2 ≠ 0 → (L : ℝ) ≤ radius k) (t : ℝ) :
    ∃ v, HasDerivAt (fun s => factor L (boost (speed β ν L) s) k) v t ∧
      v ≤ decayRate β ν k * factor L (boost (speed β ν L) t) k := by
  have hr := radius_nonneg k
  have hw := wp L k
  have hu := bp (speed β ν L) t
  have hp := speed_pos hL hn β
  by_cases hz : k.2 = 0
  · simp only [factor, ite_eq_left hz]
    exact ⟨0, hasDerivAt_const _ _, by unfold decayRate; positivity⟩
  simp only [factor, ite_eq_right hz]
  refine ⟨_, ((boost_deriv (speed β ν L) t).const_add (width L k)).mul_const _, ?_⟩
  have hdec : speed β ν L ≤ decayRate β ν k :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg L) (hk hz) hb.le) hn.le
  rw [← mul_assoc, mul_comm (decayRate β ν k)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_left hw.le) (by linarith only [hp,hdec])
      (by positivity) (by positivity)) (by positivity)

theorem cost_deriv (hL : 2 ≤ L) (hb : 0 < β) (hn : 0 < ν)
    (k : Mode) (hk : k.2 ≠ 0 → (L : ℝ) ≤ radius k) (t : ℝ) :
    ∃ v, HasDerivAt (fun s => cost L (speed β ν L) s k) v t ∧
      v ≤ (decayRate β ν k - 2 * loss L (speed β ν L) t k) * cost L (speed β ν L) t k := by
  obtain ⟨v,hv,h⟩ := prefactor_deriv hL hb hn k hk t
  have he : HasDerivAt (fun s => Real.exp (strip L (speed β ν L) s * width L k))
      (Real.exp (strip L (speed β ν L) t * width L k) *
        (-4 * loss L (speed β ν L) t k)) t := by
    convert ((strip_deriv L (speed β ν L) t).mul_const (width L k)).exp using 1
    unfold loss
    ring
  refine ⟨_, hv.mul he, ?_⟩
  have hd := loss_pos L (speed_pos hL hn β) t k
  have h' := mul_le_mul_of_nonneg_right h
    (Real.exp_pos (strip L (speed β ν L) t * width L k)).le
  have hf := cost_pos L (speed β ν L) t k
  have h'' := mul_nonneg hd.le hf.le
  unfold cost at h'' ⊢
  linarith only [h', h'']

end Weights
end DSQG.Anisotropic

