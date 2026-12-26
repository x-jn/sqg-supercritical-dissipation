/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.Growth

/-! # One step of regularization with no upper-tail assumption -/
@[expose] public section
noncomputable section
namespace DSQG.Cascade
open Set

variable {N β ν S T u : ℝ} {a : Field} {f : History}

theorem step (hf : Solves β ν a f S) (hb : 3/4 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (hN : 1 ≤ N) (hu0 : 0 ≤ u) (hw : 32 / (ν * N^β) ≤ S - u)
    (hy : ∀ t ∈ Icc u S, Y N (f t) ≤ capLevel β ν N) :
    Y (2*N) (f S) ≤ capLevel β ν (2*N) := by
  have hb0 : 0 < β := by linarith only [hb]
  have hN' := zero_lt_one.trans_le hN
  have h2 : 1 ≤ 2*N := by linarith only [hN]
  have hk := level_pos β hn hN'
  have hr := mul_pos hn (Real.rpow_pos_of_pos hN' β)
  have hus : u < S := sub_pos.mp ((by positivity : 0 < 32 / (ν * N ^ β)).trans_le hw)
  have hcc : Icc u S ⊆ Icc 0 S := Icc_subset_Icc_left hu0
  have hc := (Y_cont hf hb0 hu h2).mono hcc
  have hyy : ∀ t ∈ Icc u S, Y (2*N) (f t) ≤ 8 * capLevel β ν N :=
    fun t ht => (Y_ratio (hf.datum_at (hcc ht)).2 hN).trans
      (mul_le_mul_of_nonneg_left (hy t ht) (by norm_num))
  let v := ν * N^β * capLevel β ν N / 4
  apply after_wait hus hc (v := v) (by unfold v; positivity)
  · unfold v
    have hh := (div_le_iff₀ hr).mp hw
    linarith only [hyy u (left_mem_Icc.mpr hus.le),
      mul_le_mul_of_nonneg_right hh hk.le, level_pos β hn (by positivity : 0 < 2*N)]
  intro t ht hyt
  have ht' : t ∈ Ioo 0 S := ⟨hu0.trans_lt ht.1,ht.2⟩
  have hd := hf.datum_at (Ioo_subset_Icc_self ht')
  have h8 := hyy t (Ioo_subset_Icc_self ht)
  have hg := (grad_control hd h2).trans (drift_small β hn hN' h8)
  obtain ⟨d,hd',h⟩ := upper_deriv hf hb0 hu h2 ht' hg
  have hmid : (1/3) * capLevel β ν N ≤ Y (2*N) (f t) - Y N (f t) := by
    linarith only [level_grows hb hn hN',hyt,hy t (Ioo_subset_Icc_self ht)]
  have hdiss := (mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg hN'.le β)).trans
    (D_lower hd.2 hb0 hu hN)
  refine ⟨d,hd',?_⟩
  unfold v
  linarith only [h,mul_le_mul_of_nonneg_left h8 hr.le,
    mul_le_mul_of_nonneg_left hdiss hn.le,mul_pos hr hk]

/-- The waiting times have finite sum. Existence at the right endpoint
of the maximal smooth interval is never assumed. -/
theorem iterate (hf : FiniteMaximal β ν a f T) (hb : 3/4 ≤ β) (hu : β ≤ 1)
    (hn : 0 < ν) (hN : 1 ≤ N) (hy : Y N a ≤ capLevel β ν N / 2)
    (ht : ν * N^β * T ≤ 512) (j : ℕ) :
    let R := (2:ℝ)^j * N
    ∀ s ∈ Ico (remaining β ν N - remaining β ν R) T,
      Y R (f s) ≤ capLevel β ν R := by
  have hb0 : 0 < β := by linarith only [hb]
  have hN' := zero_lt_one.trans_le hN
  induction j with
  | zero =>
    simp only [pow_zero,one_mul,sub_self]
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · have hinit := (hf.2.1 (T/2) (by linarith only [hf.1]) (by linarith only [hf.1])).initial
      rw [← h, hinit]
      linarith only [hy,level_pos β hn hN']
    · exact first_cutoff (hf.2.1 s h hs.2) hb0 hu hn hN hy
        ((mul_le_mul_of_nonneg_left hs.2.le (by positivity)).trans ht)
  | succ j ih =>
    let R := (2:ℝ)^j * N
    have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN
    have hR' := zero_lt_one.trans_le hR
    let u := remaining β ν N - remaining β ν R
    have hu0 : 0 ≤ u := by
      have hl : N ≤ R := le_mul_of_one_le_left hN'.le (one_le_pow₀ (by norm_num))
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN'.le hl hb0.le) hn.le))
    rw [show (2:ℝ)^(j+1)*N = 2*R by unfold R; ring]
    dsimp only
    intro s hs
    have hw : 32 / (ν * R^β) ≤ s - u := by
      unfold u
      linarith only [hs.1,split_wait hb hn hR']
    have hs0 : 0 < s := hu0.trans_lt (sub_pos.mp (lt_of_lt_of_le (by positivity) hw))
    exact step (hf.2.1 s hs0 hs.2) hb hu hn hR hu0 hw
      (fun t ht => ih t ⟨ht.1,ht.2.trans_lt hs.2⟩)

end DSQG.Cascade
