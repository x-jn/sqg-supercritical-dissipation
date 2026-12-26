/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Anisotropic.Control
public import Sqg.Anisotropic.Symbol
public import Sqg.Anisotropic.Lattice
public import Sqg.Anisotropic.Wiener
public import Sqg.Anisotropic.Bridge

/-! # Global solutions in the physical sublattice -/

@[expose] public section
noncomputable section
namespace DSQG.Anisotropic
open Set GalerkinODE Weights

variable {β ν : ℝ} {L n : ℕ} {a : Field} {f : History}

/-- Inactive modes need no gain in the supporting functional. -/
private def test (L : ℕ) (P t : ℝ) (k : Mode) : ℝ :=
  if (L : ℤ) ∣ k.2 then cost L P t k else Real.exp (-2*t)

private def debit (L : ℕ) (P t : ℝ) (k : Mode) : ℝ :=
  if (L : ℤ) ∣ k.2 then loss L P t k else 1

private theorem test_eq {k : Mode} (hk : grid L k) (P t : ℝ) :
    test L P t k = cost L P t k := ite_eq_left hk

private theorem debit_eq {k : Mode} (hk : grid L k) (P t : ℝ) :
    debit L P t k = loss L P t k := ite_eq_left hk

private theorem test_deriv (hL : 2 ≤ L) (hb : 0 < β) (hn : 0 < ν)
    (t : ℝ) (k : Mode) :
    ∃ v, HasDerivAt (fun s => test L (speed β ν L) s k) v t ∧
      v ≤ (decayRate β ν k - 2 * debit L (speed β ν L) t k) *
        test L (speed β ν L) t k := by
  by_cases hk : grid L k
  · simp only [test_eq hk, debit_eq hk]
    exact cost_deriv hL hb hn k (vert_min hk) t
  have hx : ¬ (L : ℤ) ∣ k.2 := hk
  simp only [test, debit, ite_eq_right hx]
  have h0 := radius_nonneg k
  have h1 : 0 ≤ decayRate β ν k := by unfold decayRate; positivity
  refine ⟨_, ((hasDerivAt_id' t).const_mul (-2)).exp, ?_⟩
  simp only [mul_one]
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.exp_pos _).le

private theorem test_sum {P t : ℝ} {b : Field} (n : ℕ)
    (hb : ∀ k, b k ≠ 0 → grid L k) :
    (∑ k ∈ box n, test L P t k * ‖b k‖) = ∑ k ∈ box n, cost L P t k * ‖b k‖ := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : b k = 0
  · simp [hk]
  rw [test_eq (hb k hk)]

theorem galerkin_estimate (hb : 0 < β) (hn : 0 < ν) (hL : 2 ≤ L)
    (hi : Prepared β ν L a)
    (hf : Galerkin β ν a n f (finish L (speed β ν L))) :
    ∀ t ∈ Icc 0 (finish L (speed β ν L)),
      (∑ k ∈ box n, cost L (speed β ν L) t k * ‖f t k‖) ≤ speed β ν L / 2^48 := by
  have hp := speed_pos hL hn β
  have hs := lattice hf hi.1
  intro t ht
  rw [← test_sum n (hs t ht)]
  apply wiener hf (by positivity) _ (debit L (speed β ν L)) _ _ (fun s _ k => test_deriv hL hb hn s k) _ _ t ht
  · intro s _ k
    unfold test
    split
    · exact cost_pos _ _ _ _
    · exact Real.exp_pos _
  · intro s _ k
    unfold debit
    split
    · exact loss_pos _ hp _ _
    · exact one_pos
  · intro s hst p q hpa hqa
    have hpg := hs s hst p hpa
    have hqg := hs s hst q hqa
    have hpgq : grid L (p+q) := dvd_add hpg hqg
    rw [test_eq hpgq, test_eq hpg, test_eq hqg, debit_eq hpg, debit_eq hqg]
    exact control_pair hL hp hst.2 p q
      (symbol_bound hL (b1 hp hst.1) p q hpg hqg)
  · have h0 : (0:ℝ) ∈ Icc 0 (finish L (speed β ν L)) :=
      ⟨le_rfl, (finish_pos hL hp).le⟩
    rw [test_sum n (hs 0 h0), hf.initial]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) (hi.2 (box n))
    intro k hk
    simp [cut, mem_box.mp hk, Weights.init]

/-- This theorem gives actual global histories, with no assumed a priori bounds. -/
theorem global_of_prepared (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (hL : 2 ≤ L) (ha : Datum a) (hi : Prepared β ν L a) : ∃ f, Global β ν a f := by
  have hp := speed_pos hL hn β
  have hl := pos hL
  apply bridge hb hu hn ha (finish_pos hL hp)
    (by positivity : 0 < (L : ℝ)^3 * (speed β ν L / 2^48))
  intro n f hf
  have h := galerkin_estimate hb hn hL hi hf
  have hT := right_mem_Icc.mpr hf.pos.le
  exact ⟨fun t ht => control_low hL hp ht.2 (hf.support t ht) (h t ht),
    control_last hL hu hn (hf.support _ hT) (h _ hT)⟩

end DSQG.Anisotropic

