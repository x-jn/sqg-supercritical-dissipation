/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Power.Growth

/-! # Ascending the cutoffs in a summable amount of physical time -/
@[expose] public section
noncomputable section
namespace DSQG.Power
open Set
variable {N β ν S T u : ℝ} {a : Field} {f : History}

theorem step (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hN : 1 ≤ N) (hu0 : 0 ≤ u) (hw : 32 / (gap β * (ν * N^β)) ≤ S - u)
    (hy : ∀ t ∈ Icc u S, Y β N (f t) ≤ level β ν N) :
    Y β (2*N) (f S) ≤ level β ν (2*N) := by
  have hp := zero_lt_one.trans_le hN
  have h2 : 1 ≤ 2*N := by linarith only [hN]
  have hk := level_pos hb hn hp
  have hr := mul_pos hn (Real.rpow_pos_of_pos hp β)
  have hg := gap_pos hb
  have hus : u < S := sub_pos.mp ((by positivity : 0 < 32 / (gap β * (ν * N ^ β))).trans_le hw)
  have hcc : Icc u S ⊆ Icc 0 S := Icc_subset_Icc_left hu0
  have hc := (Y_cont hf hb hu h2).mono hcc
  have hyy : ∀ t ∈ Icc u S, Y β (2*N) (f t) ≤ 16 * level β ν N :=
    fun t ht => (Y_ratio (hf.datum_at (hcc ht)).2 hb hu hN).trans
      (mul_le_mul_of_nonneg_left (hy t ht) (by norm_num))
  let v := gap β * (ν * N^β) * level β ν N
  apply Cascade.after_wait hus hc (v := v) (by unfold v; positivity)
  · unfold v
    have hh := (div_le_iff₀ (mul_pos hg hr)).mp hw
    linarith only [hyy u (left_mem_Icc.mpr hus.le),
      mul_le_mul_of_nonneg_right hh hk.le, hk, level_pos hb hn (by positivity : 0 < 2*N)]
  intro t ht hyt
  have ht' : t ∈ Ioo 0 S := ⟨hu0.trans_lt ht.1,ht.2⟩
  have hd := hf.datum_at (Ioo_subset_Icc_self ht')
  have h16 := hyy t (Ioo_subset_Icc_self ht)
  have hgr := (small_drift hd.2 hb hu hn hp h2 le_rfl h16).trans
    (mul_le_mul_of_nonneg_right (cost_step hb hu hn) (Real.rpow_nonneg hp.le β))
  obtain ⟨d,hd',h⟩ := upper_deriv hf hb hu h2 ht' hgr
  have hmid : 2 * gap β * level β ν N ≤ Y β (2*N) (f t) - Y β N (f t) := by
    rw [level_double β ν hp] at hyt
    linarith only [hyt,hy t (Ioo_subset_Icc_self ht)]
  have hdiss := (mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg hp.le β)).trans
    (D_lower hd.2 hb hu hN)
  refine ⟨d,hd',?_⟩
  unfold v
  linarith only [h, mul_le_mul_of_nonneg_left h16 (mul_pos hg hr).le,
    mul_le_mul_of_nonneg_left hdiss hn.le, mul_pos (mul_pos hg hr) hk]

theorem iterate (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hN : 1 ≤ N) (hy : Y β N a ≤ level β ν N / 2)
    (ht : ν * N^β * T ≤ 2 * width β) (j : ℕ) :
    let R := (2:ℝ)^j * N
    ∀ s ∈ Ico (remaining β ν N - remaining β ν R) T,
      Y β R (f s) ≤ level β ν R := by
  have hp := zero_lt_one.trans_le hN
  have hg := gap_pos hb
  have hwid := width_pos hb
  induction j with
  | zero =>
    simp only [pow_zero,one_mul,sub_self]
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · have hinit := (hf.2.1 (T/2) (by linarith only [hf.1]) (by linarith only [hf.1])).initial
      rw [← h, hinit]
      linarith only [hy,level_pos hb hn hp]
    · exact first_cutoff (hf.2.1 s h hs.2) hb hu hn hN hy
        ((mul_le_mul_of_nonneg_left hs.2.le (by positivity)).trans ht)
  | succ j ih =>
    let R := (2:ℝ)^j * N
    have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN
    have hR' := zero_lt_one.trans_le hR
    let u := remaining β ν N - remaining β ν R
    have hu0 : 0 ≤ u := by
      have hl : N ≤ R := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (half_pos hwid).le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hl hb.le) hn.le))
    rw [show (2:ℝ)^(j+1)*N = 2*R by unfold R; ring]
    dsimp only
    intro s hs
    have hw : 32 / (gap β * (ν * R^β)) ≤ s - u := by
      unfold u
      linarith only [hs.1,split_wait hb hu hn hR']
    have hs0 : 0 < s := hu0.trans_lt (sub_pos.mp (lt_of_lt_of_le (by positivity) hw))
    exact step (hf.2.1 s hs0 hs.2) hb hu hn hR hu0 hw
      (fun t ht => ih t ⟨ht.1,ht.2.trans_lt hs.2⟩)

end DSQG.Power
