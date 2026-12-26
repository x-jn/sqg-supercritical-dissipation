/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Backward

/-!
# A terminal contact principle for a pair of norm inequalities

The inequalities need only hold sufficiently close to the terminal time.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

open Set Filter
open scoped Topology

variable {β ν T A : ℝ} {D : History} {M' H' : ℝ → ℝ}

/-- If a difference with positive Hamiltonian obeys both dissipative
inequalities on a left neighborhood, its Hamiltonian cannot tend to zero. -/
theorem no_contact (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hA : 0 < A)
    (htend : Tendsto (fun t => ham (D t)) (𝓝[<] T) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[<] T, Datum (D t) ∧ 0 < ham (D t) ∧
      HasDerivAt (fun v => mass (D v)) (M' t) t ∧ HasDerivAt (fun v => ham (D v)) (H' t) t ∧
      M' t ≤ 2 * A * mass (D t) - 2 * ν * massLoss β (D t) ∧
      -A * ham (D t) - 2 * ν * hamLoss β (D t) ≤ H' t) :
    False := by
  obtain ⟨l,hl,hall⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,hst⟩ := exists_between hl
  have h₀ := hall (show s ∈ Ioo l T from ⟨hs,hst⟩)
  have hne : D s ≠ 0 := by
    intro he
    have h₁ := h₀.2.1
    simp [he, ham, energy] at h₁
  let C := rayleigh (D s)
  have hC : 0 < C := zero_lt_one.trans_le (one_le h₀.1 hne)
  have lower (t : ℝ) (ht : t ∈ Ioo s T) :
      Real.exp (-(accum β ν A C (t-s) + A*(t-s))) * ham (D s) ≤ ham (D t) := by
    have time (u : ℝ) (hu' : u ∈ Icc 0 (t-s)) :=
      hall (show u+s ∈ Ioo l T from
        ⟨hs.trans_le (le_add_of_nonneg_left hu'.1), ((le_sub_iff_add_le.mp hu'.2).trans_lt ht.2)⟩)
    have md (u : ℝ) (hu' : u ∈ Icc 0 (t-s)) :
        HasDerivAt (fun v => mass (D (v+s))) (M' (u+s)) u := by
      simpa only [Function.comp_def, mul_one] using
        (time u hu').2.2.1.comp u ((hasDerivAt_id' u).add_const s)
    have hd (u : ℝ) (hu' : u ∈ Icc 0 (t-s)) :
        HasDerivAt (fun v => ham (D (v+s))) (H' (u+s)) u := by
      simpa only [Function.comp_def, mul_one] using
        (time u hu').2.2.2.1.comp u ((hasDerivAt_id' u).add_const s)
    have h' := barrier_ode (D:=fun u => D (u+s)) (S:=t-s)
      (M':=fun u => M' (u+s)) (H':=fun u => H' (u+s)) hb hu hn hA hC
      (fun u h' => (time u h').1)
      (fun u h' => (md u h').continuousAt.continuousWithinAt)
      (fun u h' => (hd u h').continuousAt.continuousWithinAt)
      (fun u h' => md u (Ioo_subset_Icc_self h'))
      (fun u h' => hd u (Ioo_subset_Icc_self h'))
      (fun u h' => (time u (Ioo_subset_Icc_self h')).2.2.2.2.1)
      (fun u h' => (time u (Ioo_subset_Icc_self h')).2.2.2.2.2)
      (by rw [zero_add, show C = rayleigh (D s) from rfl, quotient_mul h₀.1])
      (t-s) (right_mem_Icc.mpr (sub_nonneg.mpr ht.1.le))
    simpa only [zero_add, sub_add_cancel] using h'.2
  have hac : Continuous (accum β ν A C) := by
    unfold accum
    fun_prop
  have hc : Continuous (fun t => Real.exp (-(accum β ν A C (t-s) + A*(t-s))) * ham (D s)) :=
    by fun_prop
  have hbad := le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=T))) htend
    (by filter_upwards [Ioo_mem_nhdsLT hst] with t ht using lower t ht)
  exact (mul_pos (Real.exp_pos _) h₀.2.1).not_ge hbad

end DSQG.Rayleigh
