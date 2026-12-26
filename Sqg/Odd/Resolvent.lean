/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Odd.Reflection
public import Sqg.Odd.LocalMax
public import Sqg.Odd.Comparison

/-! # The spectral maximum test on a half strip -/

@[expose] public section
noncomputable section
namespace DSQG.North

open Set Filter MeasureTheory
variable {a : Field} {β t : ℝ} {x : Point}

theorem inner (ha : Rapid a) (h : anti a) (hx : strip x)
    (hg : 0 < scalar a x) : x.2 ∈ Ioo (0 : ℝ) Real.pi := by
  have hh (e : x.2 = 0 ∨ x.2 = Real.pi) := hg.ne' (anti_zero ha h x e)
  exact ⟨lt_of_le_of_ne hx.1 (fun e => hh (.inl e.symm)),
    lt_of_le_of_ne hx.2 (fun e => hh (.inr e))⟩

theorem anti_res (h : anti a) (t : ℝ) : anti (ellRes t a) := by
  intro k
  simp only [ellRes, h k]
  have hr : radius (flip k) = radius k := by simp [radius, flip]
  rw [hr, mul_neg]

theorem resolvent_bound (ha : Rapid a) (h : anti a) (ht : 0 < t)
    (hx : strip x) (hg : 0 ≤ scalar a x)
    (hm : ∀ z, strip z → scalar a z ≤ scalar a x) :
    t * scalar (ellRes t a) x ≤ scalar a x := by
  have he := ha.ellRes ht
  obtain ⟨y,hy,hmax⟩ := exists_max he
  refine (mul_le_mul_of_nonneg_left (hmax x hx) ht.le).trans ?_
  rcases le_or_gt (scalar (ellRes t a) y) 0 with h0|h0
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h0).trans hg
  have hloc := loc (inner he (anti_res h t) hy h0) hmax
  refine le_trans ?_ (hm y hy)
  rw [← ha.resolvent_identity ht y]
  exact (le_sub_self_iff _).mpr (laplacian_local he hloc)

theorem diss_bound (ha : Rapid a) (h : anti a) (hb : 0 < β) (hu : β < 2)
    (hx : strip x) (hg : 0 ≤ scalar a x)
    (hm : ∀ z, strip z → scalar a z ≤ scalar a x) :
    0 ≤ scalar (diss β a) x := by
  have hp : β / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  apply nonneg_of_mul_nonneg_right _ (balNorm_pos hp)
  have hi := (ha.balRepresentation hp x).2
  rw [mul_div_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)] at hi
  rw [← hi]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  exact mul_nonneg (Real.rpow_nonneg ht'.le _) (sub_nonneg.mpr
    ((le_inv_mul_iff₀ ht').mpr (resolvent_bound ha h ht' hx hg hm)))

end DSQG.North
