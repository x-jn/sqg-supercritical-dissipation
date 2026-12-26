/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Ladder.Defs

/-!
# Forward iteration from one observed dyadic radius

The induction carries the cumulative low-frequency gradient together with the
fifth-order moment at its current cutoff. Thus the initial observation need
not control separate fifth-order moments at any lower cutoff.
-/

@[expose] public section
noncomputable section
namespace DSQG.Ladder

open Set Filter Cascade Cascade.Wide
open Endpoint (scale scale_ge scale_succ)

variable {β ν K M S T u : ℝ} {a : Field} {f : History} {σ : Set.Ioc 0 β}

private def AtRadius {β : ℝ} (σ : Set.Ioc 0 β) (ν M : ℝ) (a : Field) : Prop :=
  U5 M a ≤ bound σ ν 1 M ∧ 16384 * grad M a ≤ freq σ ν 1 M

private theorem liftEstimate (ha : Rapid a) (σ : Set.Ioc 0 β) (hn : 0 < ν) (hK : 0 < K)
    (hM : 1 ≤ M) (h : U5 M a ≤ 128 * bound σ ν K M) :
    grad M (lift M a) ≤ 1024 * M * (slack σ.val * freq σ ν K M) := by
  have hg := Floor.grad_U (rapid_lift ha hM) hM
  rw [U_lift hM] at hg
  have hm := zero_lt_one.trans_le hM
  have hs := slack_pos σ.property.1
  have hf := freq_pos σ hn hK hm
  have hx : M * U5 M a ≤ (16 * M * (slack σ.val * freq σ ν K M))^2 := by
    have h' := h.trans (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 256)
      (bound_pos σ hn hK hm).le)
    unfold bound at h'
    exact (mul_le_mul_of_nonneg_left h' hm.le).trans_eq (by ring)
  have hr := (Real.sqrt_le_iff.mpr
    ⟨show 0 ≤ 16 * M * (slack σ.val * freq σ ν K M) by positivity,hx⟩)
  linarith only [hg,hr]

private theorem nextGrad (ha : Rapid a) (hu : β ≤ 1) (hn : 0 < ν) (hm : 1 ≤ M)
    (h : AtRadius σ ν M a) : 16384 * grad (2*M) a ≤ freq σ ν 1 (2*M) := by
  have hp := zero_lt_one.trans_le hm
  have hB := bound_pos σ hn zero_lt_one hp
  have h2 : U5 (2*M) a ≤ 128 * bound σ ν 1 (2*M) := by
    linarith only [U5_jump ha hm,h.1,(bound_step σ hu hn zero_lt_one hp).1,hB]
  have hhigh := liftEstimate ha σ hn zero_lt_one (twice_ge hm) h2
  have hstep := grad_band ha hm
  have hinc : grad (2*M) a ≤ grad M a + 2048 * (slack σ.val * freq σ ν 1 (2*M)) := by
    refine hstep.trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left hhigh
      (by positivity : 0 ≤ 1/M)).trans_eq (by field_simp; ring)
  have hA := freq_pos σ hn zero_lt_one (show 0 < 2*M by positivity)
  linarith only [h.2,hinc,(freq_step σ hu hn zero_lt_one hp).1,
    mul_le_mul_of_nonneg_right (slack_le σ.property.1) hA.le]

private theorem falling (ha : Datum a) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hm : 1 ≤ M) (h : AtRadius σ ν M a)
    (hh : bound σ ν 1 (2*M) ≤ U5 (2*M) a) :
    (2*M) * (2 * (F (v5 (2*M)) a - ν * G5 β (2*M) a)) <
      -(ν * M^β * bound σ ν 1 M) := by
  have hp := zero_lt_one.trans_le hm
  have hB := bound_pos σ hn zero_lt_one hp
  have hA : 0 < ν * M^β := by positivity
  have hg : 1024 * grad (2*M) a ≤ ν * M^β / 4 := by
    linarith only [nextGrad ha.2 hu hn hm h,(freq_step σ hu hn zero_lt_one hp).2,
      freq_upper σ hn hp (Real.one_le_rpow hm (offset_pos σ).le)]
  have hF : F (v5 (2*M)) a ≤ 512 * grad (2*M) a * Z5 (2*M) a :=
    (abs_le.mp (wide_flux_bound (twice_ge hm) (Or.inr rfl) ha)).2
  have hF' : (2*M)*(2*F (v5 (2*M)) a) ≤ (ν*M^β/4) * U5 (2*M) a := by
    have h' := mul_le_mul_of_nonneg_right hg (U5_nonneg (twice_ge hm) a)
    unfold U5 at h' ⊢
    linarith only [h',mul_le_mul_of_nonneg_left hF hp.le]
  have hhigh := (bound_step σ hu hn zero_lt_one hp).1.trans hh
  linarith only [hF',mul_le_mul_of_nonneg_left (G5_lower ha.2 hm hb hu) hn.le,
    mul_le_mul_of_nonneg_left h.1 hA.le,
    mul_le_mul_of_nonneg_left hhigh hA.le,mul_pos hA hB]

private theorem propagate (hf : Solves β ν a f S) (hb : 0 < β) (hu : β ≤ 1)
    (hn : 0 < ν) (hm : 1 ≤ M) (hu0 : 0 ≤ u) (ht : 64 / (ν * M^β) ≤ S-u)
    (h : ∀ t ∈ Icc u S, AtRadius σ ν M (f t)) : AtRadius σ ν (2*M) (f S) := by
  have hp := zero_lt_one.trans_le hm
  have hA : 0 < ν * M^β := by positivity
  have hB := bound_pos σ hn zero_lt_one hp
  have hsu : u < S := sub_pos.mp ((by positivity : 0 < 64 / (ν * M^β)).trans_le ht)
  refine ⟨?_,nextGrad (hf.rapid.atTime (right_mem_Icc.mpr hf.pos.le)) hu hn hm
    (h S (right_mem_Icc.mpr hsu.le))⟩
  have hc : ContinuousOn (fun t => U5 (2*M) (f t)) (Icc u S) :=
    (continuousOn_const.mul (Z5_cont hf hb hu (twice_ge hm))).mono (Icc_subset_Icc_left hu0)
  apply after_wait hsu hc (mul_pos hA hB)
  · have ha := hf.rapid.atTime (show u ∈ Icc 0 S from ⟨hu0,hsu.le⟩)
    have htime := (div_le_iff₀ hA).mp ht
    have hi := (h u (left_mem_Icc.mpr hsu.le)).1
    linarith only [U5_jump ha hm,hi,mul_le_mul_of_nonneg_right htime hB.le,
      bound_pos σ hn zero_lt_one (show 0 < 2*M by positivity)]
  intro t ht' hlarge
  have ht0 : t ∈ Ioo 0 S := ⟨hu0.trans_lt ht'.1,ht'.2⟩
  exact ⟨_,(Z5_deriv hf hb hu (twice_ge hm) ht0).const_mul (2*M),
    falling (hf.datum_at (Ioo_subset_Icc_self ht0)) hb hu hn hm
      (h t (Ioo_subset_Icc_self ht')) hlarge⟩

private theorem commonTail (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (J : ℕ)
    (hstart : width σ ν 1 (scale J) < T)
    (he : ∀ t ∈ Ico (T - width σ ν 1 (scale J)) T, AtRadius σ ν (scale J) (f t)) :
    ∃ s ∈ Ioo 0 T, ∀ t ∈ Ioo s T, ∀ i : ℕ, J ≤ i →
      U5 (scale i) (f t) ≤ bound σ ν 1 (scale i) := by
  let s := T - width σ ν 1 (scale J)/2
  let start := fun j => s - width σ ν 1 (scale j)/2
  have hp (j : ℕ) := zero_lt_one.trans_le (scale_ge j)
  have hwidth (j : ℕ) := width_pos σ hn zero_lt_one (hp j)
  have hpos (j : ℕ) (hj : J ≤ j) : 0 < start j := by
    unfold start s
    linarith only [step_width σ hn zero_lt_one hj,hstart]
  have hframe (j : ℕ) (hj : J ≤ j) : ∀ t ∈ Ico (start j) T, AtRadius σ ν (scale j) (f t) := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro t ht
      apply he t
      have ht' := ht.1
      unfold start s at ht'
      exact ⟨by linarith only [ht'],ht.2⟩
    | succ j hj ih =>
      intro t ht
      have hK' := Real.one_le_rpow (scale_ge j) (offset_pos σ).le
      have hA := freq_pos σ hn zero_lt_one (hp j)
      have hm := hp j
      have hδ := width_step σ hu hn zero_lt_one (hp j)
      rw [← scale_succ] at hδ
      have hrate : 128 / (ν * (scale j)^β) ≤ 1024 / freq σ ν 1 (scale j) := by
        rw [div_le_div_iff₀ (by positivity) hA]
        linarith only [freq_upper σ hn (hp j) hK',hA]
      have htime : 64 / (ν * (scale j)^β) ≤ t-start j := by
        have hleft := ht.1
        unfold start at hleft ⊢
        simp only [div_eq_mul_inv] at hrate hleft hδ ⊢
        linarith only [hδ,hrate,hleft]
      have ht0 : start j < t := sub_pos.mp
        ((by positivity : 0 < 64 / (ν * (scale j)^β)).trans_le htime)
      rw [scale_succ]
      exact propagate (hf.2.1 t ((hpos j hj).trans ht0) ht.2) hb hu hn (scale_ge j)
        (hpos j hj).le htime (fun r hr => ih r ⟨hr.1,hr.2.trans_lt ht.2⟩)
  have hs : s ∈ Ioo 0 T := by
    unfold s
    exact ⟨by linarith only [hstart,hf.1],sub_lt_self _ (half_pos (hwidth J))⟩
  refine ⟨s,hs,?_⟩
  intro t ht i hi
  have hst : start i ≤ t := (sub_le_self s (half_pos (hwidth i)).le).trans ht.1.le
  exact (hframe i hi t ⟨hst,ht.2⟩).1

private theorem convertTail {J : ℕ} (ha : Rapid a) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (he : ∀ j, J ≤ j → U5 (scale j) a ≤ bound σ ν 1 (scale j)) (i : ℕ) (hi : J ≤ i) :
    Y5 (scale i) a ≤ 4 * bound σ ν 1 (scale i) := by
  by_contra! h
  have hh (j : ℕ) (hj : i ≤ j) : 4 * bound σ ν 1 (scale j) < Y5 (scale j) a := by
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ j hij ih =>
      have hm := scale_ge j
      have hp := zero_lt_one.trans_le hm
      rw [scale_succ]
      linarith only [ih,Y5_split ha hm,he j (hi.trans hij),(bound_step σ hu hn zero_lt_one hp).2,
        bound_pos σ hn zero_lt_one hp]
  obtain ⟨j,hj,hv⟩ := ((eventually_ge_atTop i).and
    ((bound_grows (σ:=σ) hb hn zero_lt_one).eventually (eventually_ge_atTop (sob 5 a)))).exists
  have hs := (hh j hj).trans_le (Y5_cap ha (scale_ge j))
  change sob 5 a ≤ bound σ ν 1 (scale j) at hv
  linarith only [hs,hv,bound_pos σ hn zero_lt_one (zero_lt_one.trans_le (scale_ge j))]

/-- A finite maximal endpoint rules out simultaneous smallness of the observed
moment and the low-frequency gradient throughout the final window. -/
theorem Frame.no_window (p : Frame)
    (h : ∀ u ∈ Ico (p.t - span p.β / p.K) p.T,
      Z5 p.N (p.f u) ≤ (slack p.β * p.K)^2 ∧ 16384 * grad p.N (p.f u) ≤ p.K) : False := by
  let σ : Ioc 0 p.β := ⟨p.β,p.hb,le_rfl⟩
  have hbase : p.K ≤ freq σ p.ν 1 p.N := freq_base σ p.hn zero_lt_one p.N_pos
  have hw : width σ p.ν 1 p.N ≤ span p.β / p.K :=
    div_le_div_of_nonneg_left (span_pos p.hb).le p.K_pos hbase
  have hs0 : span p.β / p.K < p.t := by
    rw [div_lt_iff₀' p.K_pos]
    exact (show span p.β ≤ span p.β + p.J + 1 by
      linarith only [show 0 ≤ (p.J : ℝ) by positivity]).trans_lt p.room
  have hstart : width σ p.ν 1 (scale p.J) < p.T := hw.trans_lt (hs0.trans p.ht.2)
  have he : ∀ u ∈ Ico (p.T - width σ p.ν 1 (scale p.J)) p.T,
      AtRadius σ p.ν (scale p.J) (p.f u) := by
    intro u hu
    have hleft : p.T - width σ p.ν 1 p.N ≤ u := hu.1
    obtain ⟨hz,hg⟩ := h u ⟨by linarith only [hleft,hw,p.ht.2],hu.2⟩
    exact ⟨(mul_le_mul_of_nonneg_left hz p.N_pos.le).trans
      (bound_base (σ:=σ) p.hn zero_lt_one p.N_pos),hg.trans hbase⟩
  obtain ⟨s,hs,hwindow⟩ := commonTail p.hf p.hb p.hu p.hn p.J hstart he
  have hd := slack_pos σ.property.1
  have hn := p.hn
  obtain ⟨t,ht,j,hj,hbad⟩ := Endpoint.late_tail p.hf p.hb p.hu hn
    (by positivity : 0 < 4 * slack σ.val * p.ν) (slack_small σ hn) p.J hs
  have hpos := hs.1.trans ht.1
  have ha := (p.hf.2.1 t hpos ht.2).rapid.atTime (right_mem_Icc.mpr hpos.le)
  have hm := scale_ge j
  have hp := zero_lt_one.trans_le hm
  have hj' := Real.one_le_rpow hm (offset_pos σ).le
  exact hbad.not_ge ((endpoint_compare ha hm).trans
    ((mul_le_mul_of_nonneg_left (convertTail ha p.hb p.hu hn (hwindow t ht) j hj.le)
      (by positivity)).trans (to_level σ hn zero_lt_one hp hj')))

end DSQG.Ladder
