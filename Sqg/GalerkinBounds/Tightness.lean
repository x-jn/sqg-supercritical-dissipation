/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.ProjectionDrift

/-!
# Tightness of spectral mass below reciprocal-time frequencies

For each fixed tolerance there is a single inner box N such that, close
enough to the maximal time, the mass between N and any outer box R is at
most the tolerance plus C (R+1) (T-t). This does not assume strong convergence
to the terminal trace.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Topology GalerkinBounds

variable {a : Field} {β ν T : ℝ} {f : History}

theorem FiniteMaximal.projected_tightness (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ t in 𝓝[<] T, ∀ R : ℕ,
      projectedMass R (f t) - projectedMass N (f t) ≤ ε + C * ((R:ℝ)+1) * (T-t) := by
  have hmid := hf.2.1 (T/2) (half_pos hf.1) (half_lt_self hf.1)
  have ha : Rapid a := by rw [← hmid.initial]; exact hmid.rapid.atTime ⟨le_rfl,hmid.pos.le⟩
  let M := ∑' k, ‖a k‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  let C := projectionSpeed a M ν
  have hC : 0 ≤ C := projectionSpeed_nonneg a hM hn.le
  let W : Set ℝ := {w | ∃ (R : ℕ) (t : ℝ), t ∈ Ioo 0 T ∧ w = correctedMass C T R f t}
  have hne : W.Nonempty := ⟨_,0,T/2,⟨half_pos hf.1,half_lt_self hf.1⟩,rfl⟩
  have hbd : BddAbove W := by
    refine ⟨mass a,?_⟩
    rintro w ⟨R,t,ht,rfl⟩
    have hs := hf.2.1 t ht.1 ht.2
    have he := right_mem_Icc.mpr ht.1.le
    refine le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ C*((R:ℝ)+1)) (sub_nonpos.mpr ht.2.le))) ?_
    exact (projected_le (hs.rapid.atTime he) R).trans (hs.mass_le hb hu hn he)
  refine ⟨C,hC,fun ε hε => ?_⟩
  obtain ⟨w,⟨N,s,hs,rfl⟩,hw⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup W) hε)
  refine ⟨N,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  intro R
  have htp := hs.1.trans ht.1
  have hupper : correctedMass C T R f t ≤ sSup W :=
    le_csSup hbd ⟨R,t,⟨htp,ht.2⟩,rfl⟩
  have hmono := (hf.2.1 t htp ht.2).correctedMass_mono hb hu hn hM ha.abs_scalar_le T N
  have hlow : correctedMass C T N f s ≤ correctedMass C T N f t :=
    hmono ⟨hs.1.le,ht.1.le⟩ (right_mem_Icc.mpr htp.le) ht.1.le
  have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ C*((N:ℝ)+1))
    (sub_nonpos.mpr ht.2.le)
  unfold correctedMass at hw hupper hlow
  linarith only [hw,hupper,hlow,hneg]

/-- Any window R(t) with (R(t)+1)(T-t) tending to zero is tight in mass. -/
theorem FiniteMaximal.projected_window (hf : FiniteMaximal β ν a f T)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    {P : ℝ → ℕ} (hP : Tendsto (fun s => ((P s:ℝ)+1) * (T-s)) (𝓝[<] T) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ t in 𝓝[<] T, projectedMass (P t) (f t) - projectedMass N (f t) ≤ ε := by
  obtain ⟨C,_,hc⟩ := hf.projected_tightness hb hu hn
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
  have hd : Tendsto (fun s => C * (((P s:ℝ)+1) * (T-s))) (𝓝[<] T) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hP
  refine ⟨N,?_⟩
  filter_upwards [hN,hd.eventually (Iio_mem_nhds (half_pos hε))] with t ht hsmall
  have hle : C * (((P t:ℝ)+1) * (T-t)) < ε/2 := hsmall
  linarith only [ht (P t),hle]

end DSQG
