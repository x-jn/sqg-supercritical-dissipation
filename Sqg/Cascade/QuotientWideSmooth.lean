/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientWideRetain
public import Sqg.Cascade.QuotientWideWindow

/-!
# Smoothing and retention on intervals with a prescribed gradient budget
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide
open Set

variable {A B β ν M S x : ℝ} {a : Field} {f : History} {σ : Set.Ioc 0 β}

private theorem decay (ha : Rapid a) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M)
    (hA : 0 < A) (hm : ν * M^β ≤ A) (hx : 0 < x) (hx1 : x ≤ 1)
    (h : U5 M a ≤ B)
    (hc : x^(n+1) * Y5 M a = 2 * cutoff n β ν A * B / M) :
    (n+3:ℝ) * A / x * Y5 M a ≤ 2 * ν * D5 β M a := by
  have hp := zero_lt_one.trans_le hM
  have hr := cutoff_pos n β hn hA
  let L := cutoff n β ν A / x^(n+1)
  have hl : M ≤ L := (cutoff_ge n hb hn hA hp hm).trans
    (le_div_self hr.le (by positivity) (pow_le_one₀ hx.le hx1))
  have hz : 2 * L * Z5 M a ≤ Y5 M a := by
    apply le_of_mul_le_mul_left _ (show 0 < M*x^(n+1) by positivity)
    calc
      _ = 2 * cutoff n β ν A * U5 M a := by unfold U5 L; field_simp
      _ ≤ 2 * cutoff n β ν A * B := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [mul_assoc M,hc,mul_div_cancel₀ _ hp.ne']
  have hd := D5_compare ha hb hu hM hl
  have hL : 0 < L := hp.trans_le hl
  have hd' : L^β * Y5 M a ≤ 2 * D5 β M a := by
    linarith only [hd,mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hL.le β)]
  have hs : (n+3:ℝ)*A/x ≤ ν * L^β := cutoff_decay n hb hn hA hnβ hx hx1
  linarith only [mul_le_mul_of_nonneg_left hd' hn.le,
    mul_le_mul_of_nonneg_right hs (Y5_nonneg hM a)]

theorem smooth (hf : Solves β ν a f (1 / A)) (n : ℕ) (hnβ : 1 ≤ (n+1:ℝ)*β)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M)
    (hA : 0 < A) (hm : ν * M^β ≤ A) (hB : 0 < B)
    (hs : ∀ t ∈ Icc 0 (1 / A), U5 M (f t) ≤ B ∧ 1024 * grad M (f t) ≤ A) :
    Y5 M (f (1 / A)) ≤ 2 * cutoff n β ν A * B / M := by
  have hp := zero_lt_one.trans_le hM
  have hr := cutoff_pos n β hn hA
  apply polynomial_window hA (by positivity) n (Y5_cont hf hb hu hM)
  intro t ht hc
  have hx := mul_pos hA ht.1
  have hx1 := (lt_div_iff₀' hA).mp ht.2
  have htc := Ioo_subset_Icc_self ht
  have hd := (hf.datum_at htc).2
  obtain ⟨hy,hg⟩ := hs t htc
  obtain ⟨d,hd',hle⟩ := wide_upper hf hb hu hM ht hg
  exact ⟨d,hd',by linarith only [hle,decay hd n hnβ hb hu hn hM hA hm hx hx1.le hy hc]⟩

def factor (n : ℕ) {β : ℝ} (σ : Set.Ioc 0 β) :=
  Real.exp ((1 + 2*(128 * Real.exp (2*span σ.val))^β*((n:ℝ)+3))*span σ.val)

theorem factor_pos (n : ℕ) (σ : Set.Ioc 0 β) : 0 < factor n σ := Real.exp_pos _

theorem factor_one (n : ℕ) (σ : Set.Ioc 0 β) : 1 ≤ factor n σ := by
  unfold factor
  have hs := span_pos σ.property.1
  exact Real.one_le_exp_iff.mpr (by positivity)

private theorem factor_bound (n : ℕ) (hb : 0 < β) (hn : 0 < ν)
    (hA : 0 < A) (hS : 0 < S) (hs : A * S ≤ span σ.val) :
    Real.exp ((A + 2*ν*(128 * cutoff n β ν A * Real.exp (2*A*S))^β)*S) ≤ factor n σ := by
  have hr := cutoff_pos n β hn hA
  have he : Real.exp (2*A*S) ≤ Real.exp (2*span σ.val) :=
    Real.exp_le_exp.mpr (by linarith only [hs])
  have h1 : (128 * cutoff n β ν A * Real.exp (2*A*S))^β ≤
      (128 * Real.exp (2*span σ.val))^β * (((n:ℝ)+3)*A/ν) := by
    rw [mul_right_comm (128:ℝ), Real.mul_rpow (by positivity) hr.le,cutoff_pow n hb hn hA]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 128)) hb.le) (by positivity)
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*ν))) hS.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 1 + 2*(128 * Real.exp (2*span σ.val))^β*((n:ℝ)+3) by positivity))
  exact le_of_eq (by field_simp)

theorem retain (hf : Solves β ν a f S) (n : ℕ)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hM : 1 ≤ M)
    (hA : 0 < A) (hm : ν * M^β ≤ A) (hs : A * S ≤ span σ.val)
    (hg : ∀ t ∈ Ioo 0 S, 1024 * grad M (f t) ≤ A)
    (hi : Y5 M a ≤ 128 * cutoff n β ν A * Z5 M a) :
    U5 M a ≤ factor n σ * U5 M (f S) := by
  have hp := zero_lt_one.trans_le hM
  have hr := cutoff_pos n β hn hA
  have hc : M ≤ 128 * cutoff n β ν A := by linarith only [cutoff_ge n hb hn hA hp hm,hr]
  have hz := (wide_ratio hf hb hu hn hM hA (hp.trans_le hc) hc hg hi S
    (right_mem_Icc.mpr hf.pos.le)).2.trans
    (mul_le_mul_of_nonneg_right (factor_bound (σ:=σ) n hb hn hA hf.pos hs) (Z5_nonneg hM _))
  exact (mul_le_mul_of_nonneg_left hz hp.le).trans_eq (mul_left_comm _ _ _)

end DSQG.Cascade.Wide
