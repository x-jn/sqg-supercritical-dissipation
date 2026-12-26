/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Energy
public import Sqg.Shear.Lattice
public import Sqg.Shear.Schur
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Absolute convergence of the shear transfer majorant -/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

variable {β h A Y : ℝ} {a : Field}

lemma lin_nonneg (β : ℝ) (hh : 0 < h) (hA : 0 ≤ A) (hY : 0 ≤ Y) :
    0 ≤ lin β h A Y := by unfold lin alpha; positivity

lemma trilinear_nonneg (β h : ℝ) (a : Field) (p q : Mode) : 0 ≤ trilinear β h a p q :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (mul_nonneg (mul_nonneg (amp_nonneg _ _ _) (amp_nonneg _ _ _)) (amp_nonneg _ _ _)))
    (Real.rpow_nonneg (radius_nonneg _) _)

lemma linear_nonneg (β h : ℝ) (a : Field) (p q : Mode) : 0 ≤ linear β h a p q := by
  unfold linear
  split
  · exact add_nonneg (loss_nonneg _ _ _ _) (loss_nonneg _ _ _ _)
  · exact le_rfl

lemma major_nonneg (β : ℝ) (hh : 0 < h) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (a : Field) (p q : Mode) : 0 ≤ major β h A Y a p q :=
  add_nonneg (mul_nonneg (lin_nonneg β hh hA hY) (linear_nonneg _ _ _ _ _))
    (mul_nonneg (by unfold alpha; positivity)
      (add_nonneg (trilinear_nonneg _ _ _ _ _) (trilinear_nonneg _ _ _ _ _)))

private theorem triangle (hb : 0 < β) (hu : β ≤ 1) (p q : Mode) :
    radius q ^ β ≤ 2 * (radius p ^ β + radius (third p q) ^ β) := by
  have h := radius_add_le (-p) (p+q)
  rw [neg_add_cancel_left,radius_neg] at h
  rw [third,radius_neg]
  refine (Real.rpow_le_rpow (radius_nonneg _) h hb.le).trans ?_
  exact (Real.rpow_add_le_add_rpow (radius_nonneg _) (radius_nonneg _) hb.le hu).trans
    (le_mul_of_one_le_left (add_nonneg (Real.rpow_nonneg (radius_nonneg _) _)
      (Real.rpow_nonneg (radius_nonneg _) _)) (by norm_num))

theorem trilinear_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) :
    ∃ S : ℝ, HasSum (fun v : Mode × Mode => trilinear β h a v.1 v.2) S ∧
      S ≤ 512 * Real.sqrt (H h a) / Real.sqrt h * Z β h a := by
  obtain ⟨E,he,hE⟩ := amp_sum ha hh ht
  obtain ⟨L,hl,hL⟩ := loss_sum ha hb hu hh ht
  obtain ⟨hs,hD⟩ := lattice hh ht
  have hd : HasSum (fun k => ((rho h k ^ 2)⁻¹)^2) (∑' k, (rho h k ^ 4)⁻¹) := by
    refine hs.hasSum.congr_fun (fun k => ?_)
    rw [inv_pow, ← pow_mul]
  obtain ⟨S,hseries,hlow⟩ := schur (c := fun p => (rho h p ^ 2)⁻¹)
    (r := fun p => radius p ^ β) (amp_nonneg h a)
    (fun k => Real.rpow_nonneg (radius_nonneg k) _) (fun k => inv_nonneg.mpr (sq_nonneg _))
    (triangle hb hu) hd he hl
  have hz := Z_nonneg β h a
  refine ⟨S,hseries,hlow.trans ?_⟩
  calc
    _ ≤ 2 * Real.sqrt (1024 / h) * Real.sqrt (4 * H h a) * (4 * Z β h a) := by
      refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (by norm_num))
        (Real.sqrt_le_sqrt hE) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
        show Real.sqrt 1024 = 32 by
          rw [show (1024:ℝ) = 32^2 by norm_num,Real.sqrt_sq (by norm_num)],
        show Real.sqrt 4 = 2 by
          rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
      ring

private def exchange : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1, third v.1 v.2)
  invFun v := (v.1, third v.1 v.2)
  left_inv := by rintro ⟨p,q⟩; simp only [third_twice]
  right_inv := by rintro ⟨p,q⟩; simp only [third_twice]

private lemma unit_count :
    ∃ D : ℝ, HasSum (fun k : Mode => if radius k = 1 then (1:ℝ) else 0) D ∧
      0 ≤ D ∧ D ≤ 9 := by
  obtain ⟨s,hs,hc⟩ := disk_square_bound 1
  let d := fun k : Mode => if radius k = 1 then (1:ℝ) else 0
  have hout (k : Mode) (hk : k ∉ s) : d k = 0 :=
    ite_eq_right (fun he => hk (hs k he.le))
  have h0 (k : Mode) : 0 ≤ d k := by unfold d; split <;> norm_num
  have h1 (k : Mode) : d k ≤ 1 := by unfold d; split <;> norm_num
  have hd : Summable d := summable_of_ne_finset_zero hout
  refine ⟨_,hd.hasSum,tsum_nonneg h0,?_⟩
  rw [tsum_eq_sum hout]
  refine (Finset.sum_le_sum (s := s) (fun k _ => h1 k)).trans ?_
  norm_num at hc ⊢
  exact hc

theorem linear_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) :
    ∃ S : ℝ, HasSum (fun v : Mode × Mode => linear β h a v.1 v.2) S ∧
      S ≤ 72 * Z β h a := by
  obtain ⟨L,hl,hL⟩ := loss_sum ha hb hu hh ht
  obtain ⟨D,hd,h0,hD⟩ := unit_count
  have hs := hd.mul hl (hd.summable.mul_of_nonneg hl.summable
    (fun k => by change (0:ℝ) ≤ if radius k = 1 then 1 else 0; split <;> norm_num) (loss_nonneg β h a))
  refine ⟨D*L + D*L,?_,?_⟩
  · apply (hs.add (exchange.hasSum_iff.mpr hs)).congr_fun
    rintro ⟨p,q⟩
    by_cases hp : radius p = 1 <;> simp [exchange,linear,hp]
  · have hz := Z_nonneg β h a
    have h₁ := (mul_le_mul_of_nonneg_left hL h0).trans
      (mul_le_mul_of_nonneg_right hD (mul_nonneg (by norm_num) hz))
    linarith only [h₁]

theorem major_sum (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1)
    (hh : 0 < h) (ht : h ≤ 1/4) (hA : 0 ≤ A) (hY : 0 ≤ Y) :
    ∃ S : ℝ, HasSum (fun v : Mode × Mode => major β h A Y a v.1 v.2) S ∧
      S ≤ 1024 * cost β h A Y a * Z β h a := by
  obtain ⟨U,hU,hU'⟩ := linear_sum ha hb hu hh ht
  obtain ⟨L,hL,hL'⟩ := trilinear_sum ha hb hu hh ht
  have hc := lin_nonneg β hh hA hY
  have hd := zero_le_one.trans (alpha_ge hu hh ht)
  have hz := Z_nonneg β h a
  refine ⟨_,(hU.mul_left (lin β h A Y)).add
    ((hL.add (exchange.hasSum_iff.mpr hL)).mul_left (alpha β h)),?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hU' hc)
    (mul_le_mul_of_nonneg_left (add_le_add hL' hL') hd)).trans ?_
  calc
    _ ≤ lin β h A Y * (1024 * Z β h a) +
        alpha β h * (512 * Real.sqrt (H h a) / Real.sqrt h * Z β h a +
          512 * Real.sqrt (H h a) / Real.sqrt h * Z β h a) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [hz]) hc) _
    _ = _ := by unfold cost; ring

end DSQG.Shear
