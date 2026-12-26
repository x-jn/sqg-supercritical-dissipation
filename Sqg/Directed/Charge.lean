/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Defs

/-! # Size, symmetry and support of directed triad charges -/

@[expose] public section
noncomputable section
namespace DSQG.Directed

private theorem kernel_nonneg (x y z d b c : ℝ) : 0 ≤ kernel x y z d b c := by
  unfold kernel
  split
  · rename_i h
    obtain ⟨hx,hy,hz,hb,hc⟩ := h
    have hmin := lt_min hy hz
    have hm := hx.trans hmin
    have hM := (hx.trans hy).trans_le (le_max_left y z)
    have hl := sub_nonneg.mpr hmin.le
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hl hm.le))
      (div_nonneg (le_max_left _ _) (by positivity))
  · exact le_rfl

theorem charge_nonneg (a : Field) (p q : Mode) : 0 ≤ charge a p q :=
  kernel_nonneg _ _ _ _ _ _

private theorem radius_gap (p q : Mode) : |radius (third p q) - radius q| ≤ radius p := by
  have hl := radius_add_le (-p) (p+q)
  rw [neg_add_cancel_left,radius_neg] at hl
  rw [third,radius_neg,abs_le]
  constructor <;> linarith only [hl,radius_add_le p q]

private theorem phase_bound (a : Field) (p q : Mode) :
    |phase a p q| ≤ ‖a p‖ * ‖a q‖ * ‖a (third p q)‖ := by
  unfold phase
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_mul])

private theorem kernel_bound {x y z d u b c : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hd : |(z-y)*d| ≤ x * u * (x * max y z * b * c)) :
    kernel x y z d b c ≤ 24 * (x * u) := by
  unfold kernel
  split
  · rename_i h
    obtain ⟨hp,hy,hz,hb,hc⟩ := h
    have hm := hp.trans (lt_min hy hz)
    have hM := (hp.trans hy).trans_le (le_max_left y z)
    have hD : 0 < x * max y z * b * c := by positivity
    have hfrac : (min y z - x) / min y z ≤ 1 :=
      (div_le_one hm).mpr (sub_le_self _ hx)
    have hnum := (max_le (abs_nonneg _) (le_abs_self _)).trans hd
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hfrac)
      ((div_le_iff₀ hD).mpr hnum) (div_nonneg (le_max_left _ _) hD.le) (by norm_num)
  · positivity

theorem charge_le (a : Field) (p q : Mode) : charge a p q ≤ 24 * (radius p * ‖a p‖) := by
  refine kernel_bound (radius_nonneg p) (norm_nonneg _) ?_
  have hw := (abs_wedge_le p q).trans
    (mul_le_mul_of_nonneg_left (le_max_left (radius q) (radius (third p q))) (radius_nonneg p))
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (radius_gap p q)
    (mul_le_mul hw (phase_bound a p q) (abs_nonneg _) ((abs_nonneg _).trans hw))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (radius_nonneg p)).trans_eq ?_
  ring

private theorem kernel_swap (x y z d b c : ℝ) :
    kernel x z y (-d) c b = kernel x y z d b c := by
  have he : (0 < x ∧ x < z ∧ x < y ∧ 0 < c ∧ 0 < b) ↔
      (0 < x ∧ x < y ∧ x < z ∧ 0 < b ∧ 0 < c) :=
    ⟨fun ⟨h,hz,hy,hc,hb⟩ => ⟨h,hy,hz,hb,hc⟩,
      fun ⟨h,hy,hz,hb,hc⟩ => ⟨h,hz,hy,hc,hb⟩⟩
  simp only [kernel,he,min_comm z y,max_comm z y,show (y-z)*(-d) = (z-y)*d by ring,
    mul_right_comm (x * max y z) c b]

theorem charge_swap (a : Field) (p q : Mode) : charge a p (third p q) = charge a p q := by
  have ht : third p (third p q) = q := by
    apply Prod.ext <;> simp only [third,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] <;> ring
  have hp : phase a p (third p q) = phase a p q := by
    rw [phase,phase,ht,mul_right_comm]
  have hw : wedge p (third p q) = -wedge p q := by
    simp only [wedge,third,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,
      Int.cast_neg,Int.cast_add]
    ring
  rw [charge,charge,ht,hw,hp,neg_mul,kernel_swap]

theorem charge_support {a : Field} {p q : Mode} (h : 0 < charge a p q) :
    first p q ∧ 0 < (radius (third p q) - radius q) * (wedge p q * phase a p q) := by
  unfold charge kernel at h
  split at h
  · rename_i hcond
    refine ⟨⟨hcond.1,hcond.2.1,hcond.2.2.1⟩,?_⟩
    by_contra! hle
    rw [max_eq_left hle,zero_div,mul_zero] at h
    exact (lt_irrefl _ h)
  · exact (lt_irrefl _ h).elim

end DSQG.Directed
