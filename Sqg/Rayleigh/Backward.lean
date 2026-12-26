/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Difference
public import Sqg.Rayleigh.ODE
public import Sqg.Rayleigh.Endpoint
public import Sqg.Lifespan
public import Sqg.Uniqueness

/-!
# Backward uniqueness from a Fourier trace

Only one of the two solutions has to be regular at the comparison time.
No final value problem is solved. Equality of all limiting coefficients forces
agreement with a given regular solution on the preceding interval.
-/

@[expose] public section
noncomputable section
namespace DSQG
open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f g : History} {β ν S T t A : ℝ}

theorem UniformRapid.firstMom_bound (hf : UniformRapid f S) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc 0 S, firstMom (f t) ≤ A := by
  obtain ⟨B,hB,h⟩ := hf 1
  refine ⟨1 + |∑' k, B k|, by positivity, ?_⟩
  intro t ht
  have hsum := (hf.atTime ht).summable_radius
  refine (hsum.tsum_le_tsum (fun k => ?_) hB).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    (norm_nonneg _)).trans ?_
  simpa only [pow_one] using h t ht k

/-- Perturbed frequency control and lower bound on the Hamiltonian distance.
The first absolute moment bound concerns only the reference history f. -/
theorem Solves.backward_bound (hf : Solves β ν a f S) (hg : Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (hne : b ≠ a) (hA : 0 < A)
    (hbound : ∀ u ∈ Ioo 0 S, firstMom (f u) ≤ A) (ht : t ∈ Icc 0 S) :
    mass (g t - f t) ≤ moving A (rayleigh (b-a)) t * ham (g t - f t) ∧
    Real.exp (-(accum β ν A (rayleigh (b-a)) t + A*t)) * ham (b-a) ≤ ham (g t - f t) := by
  have hD (u) (h : u ∈ Icc 0 S) := datum_sub (hg.datum_at h) (hf.datum_at h)
  have hd := hD 0 (left_mem_Icc.mpr hf.pos.le)
  rw [hg.initial, hf.initial] at hd
  have hp := zero_lt_one.trans_le (one_le hd (sub_ne_zero.mpr hne))
  obtain ⟨hm,hh⟩ := diff_continuous hf hg hb hu
  have h := barrier_ode (D := fun u => g u - f u)
    (M' := fun u => diffMassSlope β ν (f u) (g u))
    (H' := fun u => diffHamSlope β ν (f u) (g u)) hb hu hn hA hp hD hm hh
    (fun _ h => (diff_deriv hf hg hb hu h).1) (fun _ h => (diff_deriv hf hg hb hu h).2)
    (fun u h => mass_slope_le (hf.datum_at (Ioo_subset_Icc_self h))
      (hg.datum_at (Ioo_subset_Icc_self h)) (hbound u h))
    (fun u h => ham_slope_ge (hf.datum_at (Ioo_subset_Icc_self h))
      (hg.datum_at (Ioo_subset_Icc_self h)) (hbound u h))
    (by rw [hg.initial, hf.initial, quotient_mul hd]) t ht
  simpa only [hg.initial, hf.initial] using h

/-- Non-coalescence at a finite left endpoint applies even if the second
solution ceases to be regular at that endpoint. -/
theorem Solves.backward_initial (hf : Solves β ν a f T)
    (hg : ∀ S, 0 < S → S < T → Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => g t k) (𝓝[<] T) (𝓝 (f T k))) : b = a := by
  by_contra hne
  obtain ⟨A,hA,hbound⟩ := hf.rapid.firstMom_bound
  have h0 (u) (h : u ∈ Ioo 0 T) :=
    ((hf.shorten h.1 h.2.le).backward_bound (hg u h.1 h.2) hb hu hn hne hA
      (fun v hv => hbound v ⟨hv.1.le, hv.2.le.trans h.2.le⟩)
      (right_mem_Icc.mpr h.1.le)).2
  have hD (u) (h : u ∈ Ioo 0 T) :=
    datum_sub ((hg u h.1 h.2).datum_at (right_mem_Icc.mpr h.1.le))
      (hf.datum_at (Ioo_subset_Icc_self h))
  have hM (u) (h : u ∈ Ioo 0 T) : mass (g u - f u) ≤ 2 * (mass b + mass a) := by
    have h' := right_mem_Icc.mpr h.1.le
    have hgt := hg u h.1 h.2
    have hft := Ioo_subset_Icc_self h
    refine (mass_sub (mass_sum (hgt.rapid.atTime h')).summable
      (mass_sum (hf.rapid.atTime hft)).summable).2.trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hgt.mass_le hb hu hn h') (hf.mass_le hb hu hn hft)) (by norm_num)
  have htend : Tendsto (fun u => ham (g u - f u)) (𝓝[<] T) (𝓝 0) := by
    refine ham_tendsto_zero (f := fun u => g u - f u) hf.pos hM
      (fun u h => (mass_sum (hD u h).2).summable) ?_
    intro k
    have hlim : Tendsto (fun s => f s k) (𝓝[<] T) (𝓝 (f T k)) := by
      have hc := (hf.mode_deriv T (right_mem_Icc.mpr hf.pos.le) k).continuousWithinAt
      exact hc.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hf.pos))
    simpa only [Pi.sub_apply, sub_self] using (htrace k).sub hlim
  have hac : Continuous (accum β ν A (rayleigh (b-a))) := by
    unfold accum
    fun_prop
  have hcont : Continuous (fun t => Real.exp (-(accum β ν A (rayleigh (b-a)) t + A*t))
      * ham (b-a)) := by fun_prop
  have hbad := le_of_tendsto_of_tendsto
    (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := T))) htend
    (by filter_upwards [Ioo_mem_nhdsLT hf.pos] with u h using h0 u h)
  obtain ⟨s,hs,hst⟩ := exists_between hf.pos
  have hd := datum_sub ((hg s hs hst).datum_at (left_mem_Icc.mpr hs.le))
    (hf.datum_at (left_mem_Icc.mpr hf.pos.le))
  rw [(hg s hs hst).initial, hf.initial] at hd
  exact (mul_pos (Real.exp_pos _) (Rayleigh.ham_pos hd (sub_ne_zero.mpr hne))).not_ge hbad

theorem Solves.backward_unique (hf : Solves β ν a f T)
    (hg : ∀ S, 0 < S → S < T → Solves β ν b g S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (htrace : ∀ k, Tendsto (fun t => g t k) (𝓝[<] T) (𝓝 (f T k))) :
    b = a ∧ EqOn g f (Ico 0 T) := by
  have heq := hf.backward_initial hg hb hu hn htrace
  subst b
  refine ⟨rfl, ?_⟩
  intro u h
  obtain ⟨S,hS,hST⟩ := exists_between h.2
  have hpos := h.1.trans_lt hS
  exact (hf.shorten hpos hST.le).unique hb hu hn _ (hg S hpos hST) ⟨h.1,hS.le⟩

/-- No finite maximal solution can converge weakly to the endpoint of
a regular trajectory starting at the same time, even with different data. -/
theorem FiniteMaximal.trace_ne_regular (hg : FiniteMaximal β ν b g T)
    (hf : Solves β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) :
    ¬ ∀ k, Tendsto (fun t => g t k) (𝓝[<] T) (𝓝 (f T k)) := by
  intro htrace
  have heq := hf.backward_initial hg.2.1 hb hu hn htrace
  subst b
  exact (lt_irrefl T) (hg.2.2 T _ hf).1

end DSQG
