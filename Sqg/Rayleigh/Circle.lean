/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Backward
public import Sqg.Rayleigh.Jet

/-!
# Rigidity at a single time and at a terminal Fourier trace

A single circle is finite on the lattice. Its modes advance by a common
scalar factor. This exact solution can be compared on either side of a
prescribed regular time without solving a general final value problem.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f : History} {β ν S T C s t : ℝ}

theorem OnCircle.rapid (ha : OnCircle C a) : Rapid a := by
  obtain ⟨P,hP⟩ := modes_below (C+1)
  intro m
  refine summable_of_ne_finset_zero (s:=P) ?_
  intro k hk
  have h : a k = 0 := by
    by_contra hn
    exact hk (hP k (by rw [ha k hn]; exact lt_add_one C))
  simp [h]

theorem OnCircle.scale (ha : OnCircle C a) (r : ℝ) : OnCircle C (r • a) := by
  intro k hk
  exact ha k (fun h => hk (by simp [h]))

theorem OnCircle.adv_zero (ha : OnCircle C a) (k : Mode) : adv a a k = 0 := by
  have he : interaction a a k ∘ Equiv.subLeft k = fun p => -interaction a a k p := by
    funext p
    change interaction a a k (k-p) = -interaction a a k p
    unfold interaction
    rw [sub_sub_cancel]
    by_cases hp : a p = 0
    · simp [hp]
    by_cases hq : a (k-p) = 0
    · simp [hq]
    have hw : wedge (k-p) p = -wedge p (k-p) := by unfold wedge; ring
    rw [coupling, coupling, hw, ha p hp, ha (k-p) hq, neg_div, Complex.ofReal_neg]
    ring
  have h := (ha.rapid.summable_interaction ha.rapid k).hasSum
  have h' := (Equiv.subLeft k).hasSum_iff.mpr h
  rw [he] at h'
  exact CharZero.eq_neg_self_iff.mp (h'.unique h.neg)

def circleFlow (β ν C T : ℝ) (a : Field) : History :=
  fun t => Real.exp (ν * C ^ β * (T-t)) • a

@[simp] theorem circleFlow_end (β ν C T : ℝ) (a : Field) :
    circleFlow β ν C T a T = a := by simp [circleFlow]

theorem OnCircle.solves (hc : OnCircle C a) (hr : RealMeanZero a)
    (β ν T : ℝ) (hS : 0 < S) :
    Solves β ν (circleFlow β ν C T a 0) (circleFlow β ν C T a) S where
  pos := hS
  initial := rfl
  reality t _ := (datum_smul _ (show Datum a from ⟨hr, hc.rapid⟩)).1
  rapid := by
    let H := fun t => Real.exp (ν * C ^ β * (T-t))
    have hh : Continuous H := by unfold H; fun_prop
    obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS.le) hh.continuousOn
    intro m
    refine ⟨_,(hc.rapid m).mul_left (H u), ?_⟩
    intro t ht k
    change weight m k * ‖(H t • a) k‖ ≤ _
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < H t from Real.exp_pos _),
      mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hu ht) (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
  equation t _ k := by
    have h : OnCircle C (circleFlow β ν C T a t) := hc.scale _
    have hs := (h.rapid.summable_interaction h.rapid k).hasSum
    change HasSum _ (adv _ _ k) at hs
    rw [h.adv_zero] at hs
    refine ⟨0,hs,HasDerivAt.hasDerivWithinAt ?_⟩
    have hd := (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (ν * C ^ β)).exp
    have hd' := hd.smul_const (a k)
    have hi : 0 - (decayRate β ν k : ℂ) * circleFlow β ν C T a t k =
        (Real.exp (ν * C ^ β * (T-t)) * (ν * C ^ β * (0 - 1))) • a k := by
      by_cases hk : a k = 0
      · simp [circleFlow,hk]
      simp only [circleFlow, Pi.smul_apply, Complex.real_smul, decayRate, hc k hk]
      push_cast
      ring
    rw [hi]
    exact hd'

/-- One circle at any regular time determines the entire preceding and
following solution on its closed interval. -/
theorem Solves.of_circle_at (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (ht : t ∈ Icc 0 S) (hc : OnCircle C (f t)) :
    EqOn f (circleFlow β ν C t (f t)) (Icc 0 S) := by
  have h := hc.solves (hf.reality t ht) β ν t hf.pos
  have h₀ : a = circleFlow β ν C t (f t) 0 := by
    rcases ht.1.eq_or_lt with hzero|hp
    · subst t
      rw [circleFlow_end,hf.initial]
    refine (h.shorten hp ht.2).backward_initial
      (fun _ hu' hu'' => hf.shorten hu' (hu''.le.trans ht.2)) hb hu hn ?_
    intro k
    rw [circleFlow_end]
    have hcont := (hf.mode_deriv t ht k).continuousWithinAt
    exact hcont.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨hp,ht.2⟩))
  rw [← h₀] at h
  exact h.unique hb hu hn f hf

theorem FiniteMaximal.not_on_circle (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ht : t ∈ Ico 0 T) (C : ℝ) :
    ¬ OnCircle C (f t) := by
  intro hc
  obtain ⟨S,hS,hST⟩ := exists_between ht.2
  have hg := hf.2.1 S (ht.1.trans_lt hS) hST
  have ht' : t ∈ Icc 0 S := ⟨ht.1,hS.le⟩
  have he := hg.of_circle_at hb hu hn ht' hc (left_mem_Icc.mpr hg.pos.le)
  rw [hg.initial] at he
  have h := hc.solves (hg.reality t ht') β ν t hf.1
  rw [← he] at h
  exact (lt_irrefl T) (hf.2.2 T _ h).1

theorem FiniteMaximal.rayleigh_strict (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    StrictAntiOn (fun t => rayleigh (f t)) (Ico 0 T) := by
  intro s hs t ht hst
  have h := hf.2.1 t (hs.1.trans_lt hst) ht.2
  have hs' : s ∈ Icc 0 t := ⟨hs.1,hst.le⟩
  have ht' := right_mem_Icc.mpr ht.1
  refine lt_of_le_of_ne (h.rayleigh_antitone hb hu hn hf.nonzero hs' ht' hst.le) ?_
  intro he
  exact hf.not_on_circle hb hu hn hs _ (h.rayleigh_rigidity hb hu hn hf.nonzero
    hs' ht' hst he.symm s (left_mem_Icc.mpr hst.le))

theorem FiniteMaximal.trace_not_on_circle (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k))) (C : ℝ) :
    ¬ OnCircle C b := by
  intro hc
  have hreal := trace_reality hf.1
    (fun t ht => (hf.2.1 t ht.1 ht.2).reality t (right_mem_Icc.mpr ht.1.le)) htrace
  refine hf.trace_ne_regular (hc.solves hreal β ν T hf.1) hb hu hn ?_
  rw [circleFlow_end]
  exact htrace

end DSQG
