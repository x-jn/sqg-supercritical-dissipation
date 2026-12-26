/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientGap
public import Sqg.Cascade.QuotientWindow

/-!
# Endpoint alternative for mass and the truncated Hamiltonian

For 1/2 ≤ β ≤ 1 any failure of strong Fourier ℓ² convergence forces
the normalized truncated Hamiltonian of the trace itself to tend to
infinity at all large radii. The proof requires only the equation before T.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade

open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f : History} {T β ν B : ℝ}

namespace Quotient

private theorem approach (hT : 0 < T) (hf : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (hb : RealMeanZero b) (hs : Summable (fun k => ‖b k‖^2))
    (hd : Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0)) (hB : 0 ≤ B)
    (hfreq : ∃ᶠ N : ℝ in atTop, N * Z N b ≤ B * normScale β N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, mass (f t) < mass b + ε := by
  intro ε hε
  have hβ' : 0 < β := by linarith only [hβ]
  have hanti : AntitoneOn (fun s => mass (f s)) (Ioo 0 T) := by
    intro u hu' v hv huv
    exact (hf v hv.1 hv.2).mass_antitone hβ' hu hn
      (show u ∈ Icc 0 v from ⟨hu'.1.le,huv⟩) (right_mem_Icc.mpr hv.1.le) huv
  by_contra hbad
  have hgap (u : ℝ) (h : u ∈ Ioo 0 T) : mass b + ε ≤ mass (f u) := by
    apply le_of_not_gt
    intro h'
    apply hbad
    filter_upwards [Ioo_mem_nhdsLT h.2] with t ht
    exact (hanti h (show t ∈ Ioo 0 T from ⟨h.1.trans ht.1,ht.2⟩) ht.1.le).trans_lt h'
  obtain ⟨D,hD,hloss⟩ := gap_loss hβ' hu (mass_nonneg b) (windowCost_pos ν B a b) hε
  let E := (fun t => mass (f t)) '' Ioo 0 T
  have hE : E.Nonempty := (nonempty_Ioo.mpr hT).image _
  have hl : BddBelow E := ⟨0, by rintro _ ⟨t,_,rfl⟩; exact mass_nonneg _⟩
  obtain ⟨m,⟨t,ht,hmt⟩,hm⟩ := exists_lt_of_csInf_lt hE
    (lt_add_of_pos_right (sInf E) (mul_pos hn hD))
  subst m
  have htend := (tendsto_rpow_atTop hβ').inv_tendsto_atTop
  obtain ⟨N,hy,hN,hw⟩ := (hfreq.and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (htend.eventually (gt_mem_nhds (sub_pos.mpr ht.2))))).exists
  have hN' := zero_lt_one.trans_le hN
  have hR := Real.rpow_pos_of_pos hN' β
  change (N^β)⁻¹ < T-t at hw
  have hi := inv_pos.mpr hR
  have htu : t < T-(N^β)⁻¹ := by linarith only [hw]
  have hu' : T-(N^β)⁻¹ ∈ Ioo 0 T := ⟨ht.1.trans htu,sub_lt_self T hi⟩
  have hv : T-(N^β)⁻¹/2 ∈ Ioo 0 T :=
    ⟨by linarith only [hi,hu'.1],sub_lt_self T (half_pos hi)⟩
  have hdrop : mass (f (T-(N^β)⁻¹/2)) + ν*D ≤ mass (f (T-(N^β)⁻¹)) := by
    apply window_drop hf hβ' hu hn hR hu'.1
    intro u h htime
    exact hloss hN' ((hf u h.1 h.2).datum_at (right_mem_Icc.mpr h.1.le))
      (slice_datum hb N) (slice_mass hb hs N) (hgap u h)
      (final_window hT hf hβ hu hn hb hs hd hB hN hy h htime)
  have hmin : sInf E ≤ mass (f (T-(N^β)⁻¹/2)) := csInf_le hl ⟨_,hv,rfl⟩
  exact hm.not_ge ((add_le_add hmin le_rfl).trans (hdrop.trans (hanti ht hu' htu.le)))

theorem strong_of_mass (hT : 0 < T) (hs : ∀ t ∈ Ioo 0 T, Rapid (f t))
    (hb : Summable (fun k => ‖b k‖^2))
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, mass (f t) < mass b + ε) :
    Tendsto (fun t => mass (f t - b)) (𝓝[<] T) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall (fun _ =>
    hc.trans_le (mass_nonneg _)), ?_⟩
  intro ε hε
  obtain ⟨P,hP⟩ := ((mass_sum_l2 hb).eventually
    (lt_mem_nhds (show mass b - ε/16 < mass b by linarith only [hε]))).exists
  change mass b - ε/16 < ∑ k ∈ P, ‖b k‖^2 at hP
  let W := fun (t : ℝ) k => 2 * (‖f t k‖^2 + ‖b k‖^2) - ‖(f t-b) k‖^2
  have hlim : Tendsto (fun t => ∑ k ∈ P, W t k) (𝓝[<] T)
      (𝓝 (∑ k ∈ P, (2*(‖b k‖^2 + ‖b k‖^2) - ‖b k - b k‖^2))) := by
    refine tendsto_finsetSum _ (fun k _ => ?_)
    exact (tendsto_const_nhds.mul (((htrace k).norm.pow 2).add tendsto_const_nhds)).sub
      (((htrace k).sub tendsto_const_nhds).norm.pow 2)
  have hfin : 4 * mass b - ε/2 <
      ∑ k ∈ P, (2*(‖b k‖^2 + ‖b k‖^2) - ‖b k-b k‖^2) := by
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,← Finset.mul_sum,
      Finset.sum_add_distrib]
    linarith only [hP,hε]
  filter_upwards [Ioo_mem_nhdsLT hT,hlim.eventually (lt_mem_nhds hfin),
    hm (ε/4) (by positivity)] with t ht hfin' hm'
  have h := mass_sum (hs t ht)
  have hw : HasSum (W t) (2*(mass (f t)+mass b) - mass (f t-b)) :=
    ((h.add (mass_sum_l2 hb)).mul_left 2).sub (mass_sum_l2 (mass_sub h.summable hb).1)
  have hw0 : ∀ k, 0 ≤ W t k := by
    intro k
    unfold W
    rw [Pi.sub_apply]
    apply sub_nonneg.mpr
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    linarith only [sq_nonneg (‖f t k‖ - ‖b k‖)]
  have hsum := hw.summable.sum_le_tsum P (fun k _ => hw0 k)
  rw [hw.tsum_eq] at hsum
  change 4 * mass b - ε/2 < ∑ k ∈ P, W t k at hfin'
  linarith only [hsum,hfin',hm']

end Quotient

/-- A bounded subsequence of normalized terminal Hamiltonian cutoffs is
enough for strong L² convergence. There is no upper scale restriction. -/
theorem strong_trace_of_cutoffs (hT : 0 < T) (hf : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hB : 0 ≤ B) (hfreq : ∃ᶠ N : ℝ in atTop, N * Z N b ≤ B * normScale β N) :
    Tendsto (fun t => mass (f t - b)) (𝓝[<] T) (𝓝 0) := by
  have hβ' : 0 < β := by linarith only [hβ]
  have hr (t) (ht : t ∈ Ioo 0 T) :=
    (hf t ht.1 ht.2).datum_at (right_mem_Icc.mpr ht.1.le)
  have hm (t) (ht : t ∈ Ioo 0 T) :=
    (hf t ht.1 ht.2).mass_le hβ' hu hn (right_mem_Icc.mpr ht.1.le)
  have hb := trace_reality hT (fun t ht => (hr t ht).1) htrace
  have hs := (trace_mass hT hm (fun t ht => (hr t ht).2) htrace).1
  have hd : Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0) := by
    have hsub (t) (ht : t ∈ Ioo 0 T) := mass_sub (mass_sum (hr t ht).2).summable hs
    refine ham_tendsto_zero (f:=fun t => f t-b) (M:=2*(mass a+mass b))
      hT ?_ (fun t ht => (hsub t ht).1) ?_
    · exact fun t ht => (hsub t ht).2.trans (by linarith only [hm t ht])
    · intro k
      simpa only [Pi.sub_apply,sub_self] using (htrace k).sub (tendsto_const_nhds (x:=b k))
  exact Quotient.strong_of_mass hT (fun t ht => (hr t ht).2) hs htrace
    (Quotient.approach hT hf hβ hu hn hb hs hd hB hfreq)

/-- Consequently a mass defect can occur only with divergence at every
large cutoff, not just a sequence witnessing loss of critical summability. -/
theorem mass_defect_growth (hT : 0 < T) (hf : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hdefect : ¬ Tendsto (fun t => mass (f t - b)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun N : ℝ => N * Z N b / normScale β N) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro B
  by_contra hbad
  refine hdefect (strong_trace_of_cutoffs hT hf hβ hu hn htrace (le_max_left 0 B) ?_)
  intro h
  apply hbad
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with N hN hn'
  refine (le_div_iff₀ (Real.rpow_pos_of_pos hn' (2*β-1))).mpr ?_
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 B)
    (Real.rpow_nonneg hn'.le (2*β-1))).trans (not_le.mp hN).le

end DSQG.Cascade
