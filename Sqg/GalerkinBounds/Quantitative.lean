/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.GalerkinBounds.Lattice
public import Sqg.GalerkinODE
public import Sqg.Compact
public import Sqg.Lifespan

/-! # A quantitative continuation test on the square torus

For the inhomogeneous Fourier weights (1+|k|)³, a norm bound N > 0
allows a time step of (576 N)⁻¹. The estimate for finite maximal
solutions follows by restarting the actual equation, including time zero.
-/

@[expose] public section
noncomputable section
namespace DSQG

open Set Filter Topology
variable {β ν N S T t : ℝ} {a : Field} {f : History}

theorem exists_through_sob_three (hn : 0 ≤ ν) (ha : Datum a) (hN : 0 < N)
    (h0 : sob 3 a ≤ N^2) (hS : 0 < S) (ht : S ≤ (576*N)⁻¹) :
    ∃ f, Solves β ν a f S := by
  choose F hg using fun n => galerkin_exists_nonneg (β := β) hn ha.1 n hS
  have hb := GalerkinBounds.uniform hn hN
    (ht.trans (GalerkinBounds.duration_lower hN)) ha.2 h0 hg
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨g, hg', _⟩ := solves_of_galerkin_with_limit hg hb u hu
  exact ⟨g, hg'⟩

theorem FiniteMaximal.sob_three_lifespan (hf : FiniteMaximal β ν a f T)
    (hn : 0 ≤ ν) (ht : t ∈ Ico 0 T) (hN : 0 < N) (h0 : sob 3 (f t) ≤ N^2) :
    (576*N)⁻¹ < T - t := by
  apply lt_of_not_ge
  intro hreach
  have hx := hf.2.1 ((t+T)/2) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
  have htx : t ∈ Icc 0 ((t+T)/2) := ⟨ht.1, by linarith [ht.2]⟩
  have ha : Datum (f t) := ⟨hx.reality t htx, hx.rapid.atTime htx⟩
  obtain ⟨g, hg⟩ := exists_through_sob_three (β := β) hn ha hN h0
    (sub_pos.mpr ht.2) hreach
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have hs : Solves β ν a g T := by simpa only [sub_zero, hx.initial] using hg
    exact lt_irrefl T (hf.2.2 T g hs).1
  · have hs := (hf.2.1 t h ht.2).append hg
    have hu := (hf.2.2 _ _ hs).1
    linarith only [hu]

/-- A lower bound for any finite maximal solution, with no assumption
on the location or spatial mechanism of a singularity. -/
theorem FiniteMaximal.sob_three_rate (hf : FiniteMaximal β ν a f T)
    (hn : 0 ≤ ν) (ht : t ∈ Ico 0 T) :
    (576 * (T-t))⁻¹ < Real.sqrt (sob 3 (f t)) := by
  have hp : 0 < T-t := sub_pos.mpr ht.2
  have hN : 0 < (576 * (T-t))⁻¹ := by positivity
  apply lt_of_not_ge
  intro h
  have hbad := hf.sob_three_lifespan hn ht hN (Real.sqrt_le_iff.mp h).2
  have he : (576 * (576 * (T-t))⁻¹)⁻¹ = T-t := by field_simp
  exact lt_irrefl _ (he ▸ hbad)

theorem FiniteMaximal.sob_three_blowup (hf : FiniteMaximal β ν a f T)
    (hn : 0 ≤ ν) : Tendsto (fun t => sob 3 (f t)) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro M
  let N := Real.sqrt (|M| + 1)
  have hN : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hnear : max 0 (T - (576*N)⁻¹) < T := max_lt hf.1 (sub_lt_self _ (by positivity))
  filter_upwards [Ioo_mem_nhdsLT hnear] with t ht
  obtain ⟨hp, hn'⟩ := max_lt_iff.mp ht.1
  apply le_of_not_gt
  intro hlt
  have hsmall : sob 3 (f t) ≤ N^2 := by
    rw [show N^2 = |M| + 1 from Real.sq_sqrt (by positivity)]
    exact hlt.le.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hbad := hf.sob_three_lifespan hn ⟨hp.le, ht.2⟩ hN hsmall
  linarith only [hn', hbad]

end DSQG
