/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Cascade.QuotientSlice

/-!
# Hamiltonian control throughout a final interval

A single bounded terminal moment at radius N controls the distance from
the corresponding Fourier projection throughout the preceding interval
of length N to the power -β.
-/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Quotient

open Set Filter Rayleigh
open scoped Topology

variable {a b : Field} {f : History} {t T β ν N B : ℝ}

private theorem terminal_bound {H H' : ℝ → ℝ} {A L : ℝ}
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt H (H' s) s)
    (hb : ∀ s ∈ Ioo 0 T, -A * H s ≤ H' s)
    (hlim : Tendsto H (𝓝[<] T) (𝓝 L)) (ht : t ∈ Ioo 0 T) :
    H t ≤ Real.exp (A*(T-t)) * L := by
  let P := fun s => Real.exp (A*(s-t)) * H s
  have hp (s) (hs : s ∈ Ioo 0 T) :
      HasDerivAt P (Real.exp (A*(s-t)) * A * H s + Real.exp (A*(s-t)) * H' s) s := by
    have hlin : HasDerivAt (fun u => A*(u-t)) A s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t).const_mul A
    exact hlin.exp.mul (hd s hs)
  have hmono : MonotoneOn P (Ioo 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun s hs => (hp s hs).continuousAt.continuousWithinAt)
      (f':=fun s => Real.exp (A*(s-t)) * A * H s + Real.exp (A*(s-t)) * H' s) ?_ ?_
    · rw [isOpen_Ioo.interior_eq]
      exact fun s hs => (hp s hs).hasDerivWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro s hs
      linarith only [mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos (A*(s-t))).le]
  have hc : Continuous (fun s => Real.exp (A*(s-t))) := by fun_prop
  have hl : Tendsto P (𝓝[<] T) (𝓝 (Real.exp (A*(T-t)) * L)) :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  have he : P t ≤ Real.exp (A*(T-t)) * L := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    exact hmono ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1.le
  simpa only [P,sub_self,mul_zero,Real.exp_zero,one_mul] using he

private theorem frozen_deriv (hf : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (ha : Datum b) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ham (f s-b))
      (perturbedHam β ν b (f t) ((-1:ℝ) • rhs β ν b)) t := by
  obtain ⟨S,hS,hST⟩ := exists_between ht.2
  have he : Jet S (fun _ => (-1:ℝ) • rhs β ν b) :=
    (Jet.const (datum_rhs ha hb hu ν)).scale _
  refine (perturbed_deriv (hf S (ht.1.trans hS) hST) hb hu
    (Jet.const ha) he ?_ le_rfl (show t ∈ Ioo 0 S from ⟨ht.1,hS⟩)).2
  intro s k
  simpa using hasDerivAt_const s (b k)

def windowCost (ν B : ℝ) (a b : Field) : ℝ :=
  Real.exp (rate ν (comparisonCost ν B (mass a) (mass b))) * (mass b + 1)

theorem windowCost_pos (ν B : ℝ) (a b : Field) : 0 < windowCost ν B a b :=
  mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (mass_nonneg b) one_pos)

theorem final_window (hT : 0 < T) (hf : ∀ S, 0 < S → S < T → Solves β ν a f S)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hn : 0 < ν)
    (hb : RealMeanZero b) (hs : Summable (fun k => ‖b k‖^2))
    (hd : Tendsto (fun t => ham (f t - b)) (𝓝[<] T) (𝓝 0))
    (hB : 0 ≤ B) (hN : 1 ≤ N) (hy : N * Z N b ≤ B * normScale β N)
    (ht : t ∈ Ioo 0 T) (hw : N^β * (T-t) ≤ 1) :
    N * ham (f t - slice N b) ≤ windowCost ν B a b := by
  let s := slice N b
  let K := comparisonCost ν B (mass a) (mass b)
  let A := rate ν K
  let e := (-1:ℝ) • rhs β ν s
  have hK : 0 ≤ K := comparisonCost_nn ν hB a b
  have hA : 0 < A := rate_pos hn hK
  have hp := zero_lt_one.trans_le hN
  have hβ' : 0 < β := by linarith only [hβ]
  have hdata : Datum s := slice_datum hb N
  have he : Datum e := datum_smul _ (datum_rhs hdata hβ' hu ν)
  have hu' (u : ℝ) (h : u ∈ Ioo 0 T) :=
    (hf u h.1 h.2).datum_at (right_mem_Icc.mpr h.1.le)
  have hlim := slice_limit hT (fun u h => (hu' u h).2) hs hd hdata.2
  have hlin : ham (f t - s) + 1/N ≤ Real.exp (A*N^β*(T-t)) * (ham (b-s) + 1/N) := by
    refine terminal_bound (H:=fun u => ham (f u-s) + 1/N)
      (H':=fun u => perturbedHam β ν s (f u) e)
      (fun _ h => (frozen_deriv hf hβ' hu hdata h).add_const (1/N)) ?_
      (hlim.add_const (1/N)) ht
    intro u h
    have hm := (hf u h.1 h.2).mass_le hβ' hu hn (right_mem_Icc.mpr h.1.le)
    obtain ⟨h₁,h₂,h₃⟩ := slice_bounds hβ hu ν hb hs hB hN hy (hu' u h).2 hm
    exact frozen_slope (hu' u h) hdata he.2 hβ hu hn hN hK h₁ h₂ h₃
  have hex : Real.exp (A*N^β*(T-t)) ≤ Real.exp A := by
    rw [Real.exp_le_exp,mul_assoc]
    exact mul_le_of_le_one_right hA.le hw
  have hcost : ham (b-s) + 1/N ≤ N⁻¹ * mass b + 1/N :=
    add_le_add (slice_tail hb hs hN) le_rfl
  have hh := ham_nn (b-s)
  calc
    _ ≤ N * (ham (f t-s) + 1/N) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hp.le
    _ ≤ N * (Real.exp A * (N⁻¹ * mass b + 1/N)) :=
      mul_le_mul_of_nonneg_left (hlin.trans
        (mul_le_mul hex hcost (by positivity) (Real.exp_pos _).le)) hp.le
    _ = _ := by
      change _ = Real.exp A * (mass b + 1)
      field_simp

end DSQG.Cascade.Quotient
