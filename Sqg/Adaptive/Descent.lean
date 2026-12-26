/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Adaptive.Stage
public import Sqg.Adaptive.Price
public import Sqg.Adaptive.Short
public import Sqg.Adaptive.Contact
public import Sqg.Adaptive.Parameters

/-! # Induction from the largest cutoff to the lattice scale -/

@[expose] public section
noncomputable section
namespace DSQG.Adaptive
open Set Ladder
open Cascade.Wide (span span_pos)

variable (p : Frame) {B : Barrier} {m : ℕ} {u : ℝ}

def active (B : Barrier) (m : ℕ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ span p.β + m ∧ v-u ≤ span p.β ∧
    pot p B m u ≤ cap p.β / 2 ∧
    (∀ i ∈ Icc m p.J, p.h i u < B i) ∧
    ((u = 0 ∧ Real.exp (startCost p.β) * p.h m u < B m) ∨
        quote p.β (pot p B m u) * p.h m u < p.y m u) ∧
    ∃ z ∈ Icc u v, ∃ i ∈ Icc m p.J, B i ≤ p.h i z

theorem first (hp : prepared p B) : active p B 0 := by
  refine ⟨0,span p.β,le_rfl,(span_pos p.hb).le,by simp,by simp,hp.2.2.2,?_,
    Or.inl ⟨rfl,hp.2.2.1⟩,must_reach p hp⟩
  intro i hi
  exact (hp.2.1 i hi.2).trans (half_lt_self (hp.1.1.1 i hi.2))

private theorem next_hit (hl : light p B) (hm : m ≤ p.J) (hu : 0 ≤ u) (ht : u+1 ≤ p.top)
    (hy : unitCost p.β * B m < p.y m u) :
    ∃ z ∈ Icc u (u+1), ∃ i ∈ Icc m p.J, B i ≤ p.h i z := by
  by_contra! hn
  apply hy.not_ge
  refine p.unit_smooth hu ht (hl.1.1 _ hm) ?_
  intro z hz
  have ha := p.path_datum (z := z) ⟨hu.trans hz.1,hz.2.trans ht⟩
  have hh : held p B m z := fun i hi => (hn z hz i hi).le
  exact ⟨hh _ ⟨le_rfl,hm⟩,(grad_light p hl hm ha.2 hh).trans (by norm_num)⟩

theorem advance (hl : light p B) (hm : m < p.J) (hx : active p B m) :
    active p B (m+1) := by
  obtain ⟨u,v,hu,huv,hv,hL,hp,hb,hq,hit⟩ := hx
  obtain ⟨w,hw,hh,j,hj,he⟩ := contact p hu huv (p.top_bound hm.le hv) hb hit
  have hwv := hw.2.trans hv
  have hwu := (sub_le_sub_right hw.2 u).trans hL
  obtain ⟨ha,ha',hg,hc,hd⟩ := stage p hl.1 hm hu hw.1 hwv hwu hp hh
  have hw' : w ∈ Icc 0 p.top := ⟨hu.trans hw.1.le,p.top_bound hm.le hwv⟩
  have hlo := below p hl.1 hm.le hw' hwv (hh w ⟨hw.1.le,le_rfl⟩) hc
  have he' : p.h m w = B m := by
    rcases hj.1.eq_or_lt with rfl | h
    · exact he
    exact False.elim ((hlo j ⟨h,hj.2⟩).ne he)
  obtain ⟨hy,hr⟩ := pay p hl.1 hm hu hw.1 hwv hwu hp ha ha' hg hd he' hq
  have hcost : pot p B (m+1) w ≤ cap p.β / 2 := by
    have hz := part_nn p hl.1 hm hw'
    have hm' := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (span_pos p.hb).le) ha.le
    linarith only [hd,hp,hz,hm']
  have htime : w + 1 ≤ span p.β + ((m+1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ,← add_assoc]
    exact add_le_add_left hwv _
  exact ⟨w,w+1,hw'.1,le_add_of_nonneg_right zero_le_one,htime,
    by simpa using span_ge p.hb,hcost,hlo,Or.inr hr,
    next_hit p hl hm hw'.1 (p.top_bound hm htime) hy⟩

theorem lower {δ : ℝ} (ht : tiny p.β δ)
    (hm : mass p.a / p.K^2 < bar δ p.J) : threshold p.β δ ≤ observation p := by
  by_contra! hn
  have hp := prepare p ht hn
  have hi : ∀ m ≤ p.J, active p (hill p δ) m := by
    intro m h
    induction m with
    | zero => exact first p hp
    | succ m ih => exact advance p hp.1 h (ih (Nat.le_of_succ_le h))
  obtain ⟨u,v,hu,_,hv,_,_,_,_,z,hz,i,hi,he⟩ := hi p.J le_rfl
  have heq := le_antisymm hi.2 hi.1
  subst i
  have hs := p.last hm (z := z) ⟨hu.trans hz.1,hz.2.trans (p.top_bound le_rfl hv)⟩
  exact hs.not_ge ((hill_bar p ht.1 _ le_rfl).trans he)

end DSQG.Adaptive
