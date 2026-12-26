/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.DirectedExample.Value
public import Sqg.Fourier.Lifespan

/-!
# Large signed excess on a positive time interval of a global solution
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed
open Set Filter Topology

/-- Each individual row is a finite sum on a fixed square. -/
theorem row_finite (q : Mode) :
    ∃ s : Finset Mode, ∀ (b : Field) (N : ℝ), signedHigh b N q =
      ∑ p ∈ s, if N < radius p then signed b p q else 0 := by
  obtain ⟨s,hs,_⟩ := disk_square_bound (radius q)
  refine ⟨s,fun b N => tsum_eq_sum (s := s) ?_⟩
  intro p hp
  have h : ¬first p q := fun hf => hp (hs p hf.2.1.le)
  simp [signed,split,h]

theorem high_tendsto {f : History} {l : Filter ℝ} {b : Field} {q : Mode}
    (h : ∀ k, Tendsto (fun t => f t k) l (𝓝 (b k))) (hq : b q ≠ 0) (N : ℝ) :
    Tendsto (fun t => signedHigh (f t) N q) l (𝓝 (signedHigh b N q)) := by
  obtain ⟨s,hs⟩ := row_finite q
  simp only [hs]
  refine tendsto_finsetSum (f := fun p t => if N < radius p then signed (f t) p q else 0)
    s (fun p _ => ?_)
  by_cases hN : N < radius p
  · simp only [ite_eq_left hN,signed]
    have he (k : Mode) :
        Tendsto (fun t => modeEnergy (f t) k) l (𝓝 (modeEnergy b k)) :=
      tendsto_const_nhds.mul ((h k).norm.pow 2)
    have heq : 0 < modeEnergy b q :=
      mul_pos (pow_pos (zero_lt_one.trans_le (one_le_weight _ _)) _)
        (pow_pos (norm_pos_iff.mpr hq) _)
    have hn : modeEnergy b q + modeEnergy b (third p q) ≠ 0 :=
      (add_pos_of_pos_of_nonneg heq (modeEnergy_nonneg _ _)).ne'
    have hh : Tendsto (fun t => split (f t) p q) l (𝓝 (split b p q)) := by
      by_cases hf : first p q
      · simp only [split,ite_eq_left hf,block,phase]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
          (Complex.continuous_re.continuousAt.tendsto.comp
            (((h p).mul (h q)).mul (h (third p q)))))
      · simp only [split,ite_eq_right hf]
        exact tendsto_const_nhds
    exact hh.div ((he q).add (he (third p q))) hn
  · simp only [ite_eq_right hN]
    exact tendsto_const_nhds

theorem row_initial {β ν S : ℝ} {b : Field} {f : History} {q : Mode}
    (hf : Solves β ν b f S) (hq : b q ≠ 0) (N : ℝ) :
    Tendsto (fun t => signedHigh (f t) N q) (𝓝[>] 0) (𝓝 (signedHigh b N q)) := by
  apply high_tendsto _ hq
  intro k
  obtain ⟨z,_,hd⟩ := hf.equation 0 ⟨le_rfl,hf.pos.le⟩ k
  rw [← hf.initial]
  exact hd.continuousWithinAt.tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hf.pos))

end DSQG.Directed

namespace DSQG.DirectedExample
open Set Filter Topology DSQG.Directed

/-- A positive interval of arbitrarily large net production can coexist
with global smoothness. No assertion on the interval length is made. -/
theorem large_global {β ν : ℝ} (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (L : ℝ) :
    ∃ φ θ, SmoothDatum φ ∧ ClassicalGlobal β ν φ θ ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ν * radius q ^ β + L < signedHigh (coeff (θ t)) 0 q := by
  obtain ⟨C,hC,hval⟩ := row_value
  obtain ⟨m,hm⟩ := exists_gt (max 0 ((ν * radius q ^ β + L) / C))
  obtain ⟨hm₀,hL⟩ := max_lt_iff.mp hm
  obtain ⟨d,hd,f,hf⟩ := small_global hb hu hn hm₀
  have ha := datum m d
  refine ⟨scalar (a m d),fun t => scalar (f t),ha.toSmoothDatum,hf.toClassical ha hb hu,?_⟩
  have hs := (hf 1 one_pos).1
  have hq : a m d q ≠ 0 := by
    have he : a m d q = (d:ℂ) := by norm_num [a,modes,q,p,Prod.ext_iff]
    rw [he]
    exact_mod_cast hd.ne'
  have hbnd : ν * radius q ^ β + L < signedHigh (a m d) 0 q := by
    rw [hval m d hd]
    exact (div_lt_iff₀' hC).mp hL
  have hev := (row_initial hs hq 0).eventually (lt_mem_nhds hbnd)
  filter_upwards [hev, Icc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht hit
  rw [(hs.datum_at hit).coeff_scalar]
  exact ht

end DSQG.DirectedExample
