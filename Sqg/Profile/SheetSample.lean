/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Profile.SheetRatio
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# A nonzero sheet in the domain of the residual theorem

The pole is one unit below the boundary in four dimensions. Both
harmonicity checks are computations of the actual Euclidean Laplacian.
The two traces on the three-dimensional base are
G(y) = (1+|y|²)⁻¹ and F(y) = 2(1+|y|²)⁻².
-/

@[expose] public section
noncomputable section
namespace DSQG.Profile.Sheet
namespace Sample

open Set Filter Topology InnerProductSpace Laplacian
open scoped RealInnerProductSpace

abbrev b := EuclideanSpace.basisFun (Fin 4) ℝ
def shift (z : Upper 3) : Upper 3 := z + b 0
def r (z : Upper 3) (i : Fin 4) : ℝ := shift z i
def q (z : Upper 3) : ℝ := ‖shift z‖^2

def H (z : Upper 3) : ℝ := (q z)⁻¹
def V (z : Upper 3) : ℝ := 2 * r z 0 * H z ^ 2

private lemma r_zero (z : Upper 3) : r z 0 = z 0 + 1 := by
  simp [r,shift,b,EuclideanSpace.basisFun_apply]

private lemma q_eq (z : Upper 3) : q z = ‖z‖^2 + 2 * z 0 + 1 := by
  rw [q,shift,norm_add_sq_real,b.norm_eq_one]
  simp [b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]

private lemma q_height (t : ℝ) (y : Space 3) :
    q (atHeight t y) = (t+1)^2 + ‖y‖^2 := by
  rw [q_eq,norm_atHeight_sq,height_atHeight]
  ring

private lemma q_pos {z : Upper 3} (hz : z ∈ upper 3) : 0 < q z := by
  rw [q_eq]
  have h : 0 ≤ z 0 := hz
  positivity

private lemma smooth_q : ContDiff ℝ 2 q :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)

private lemma smooth_H {z : Upper 3} (hz : q z ≠ 0) : ContDiffAt ℝ 2 H z :=
  smooth_q.contDiffAt.inv hz

private lemma smooth_V {z : Upper 3} (hz : q z ≠ 0) : ContDiffAt ℝ 2 V z := by
  have hr : ContDiff ℝ 2 (fun z : Upper 3 => r z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp (contDiff_id.add contDiff_const)
  exact (contDiffAt_const.mul hr.contDiffAt).mul ((smooth_H hz).pow 2)

private lemma r_line (z : Upper 3) (i j : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => r (z+s • b i) j) (b i j) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    ((line_deriv z (b i) t).add_const (b 0))

private lemma H_line (z : Upper 3) (i : Fin 4) (t : ℝ) (ht : q (z+t • b i) ≠ 0) :
    HasDerivAt (fun s : ℝ => H (z+s • b i))
      (-2 * r (z+t • b i) i * H (z+t • b i)^2) t := by
  have hd : HasDerivAt (fun s : ℝ => q (z+s • b i)) (2 * r (z+t • b i) i) t := by
    have h := ((line_deriv z (b i) t).add_const (b 0)).norm_sq
    simpa [q,r,shift,b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right] using h
  simpa only [H,neg_mul,div_eq_mul_inv,inv_pow] using! hd.inv ht

private lemma V_line (z : Upper 3) (i : Fin 4) (t : ℝ) (ht : q (z+t • b i) ≠ 0) :
    HasDerivAt (fun s : ℝ => V (z+s • b i))
      (2 * b i 0 * H (z+t • b i)^2 - 8 * r (z+t • b i) 0 * r (z+t • b i) i *
        H (z+t • b i)^3) t := by
  convert! ((r_line z i 0 t).const_mul 2).mul ((H_line z i t ht).pow 2) using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  norm_num only [Nat.reduceSub,pow_one]
  ring

private lemma near_q {z : Upper 3} (hz : q z ≠ 0) (i : Fin 4) :
    ∀ᶠ t in 𝓝 (0 : ℝ), q (z+t • b i) ≠ 0 :=
  (line_tendsto z (b i)).eventually (smooth_q.continuous.continuousAt.eventually_ne hz)

private lemma hessian_H {z : Upper 3} (hz : q z ≠ 0) (i : Fin 4) :
    iteratedFDeriv ℝ 2 H z ![b i,b i] =
      -2 * H z ^ 2 + 8 * (r z i)^2 * H z ^ 3 := by
  apply hessian_of_line (smooth_H hz) (b i) ((near_q hz i).mono (H_line z i))
  have d := H_line z i 0 (by simpa using hz)
  have e : b i i = 1 := by simp [b,EuclideanSpace.basisFun_apply]
  convert ((r_line z i i 0).const_mul (-2)).mul (d.pow 2) using 1
  simp only [Pi.pow_apply,e,zero_smul,add_zero,Nat.cast_ofNat]
  norm_num only [Nat.reduceSub,pow_one]
  ring

private lemma hessian_V {z : Upper 3} (hz : q z ≠ 0) (i : Fin 4) :
    iteratedFDeriv ℝ 2 V z ![b i,b i] =
      -16 * (b i 0 * r z i) * H z ^ 3 - 8 * r z 0 * H z ^ 3 +
        48 * r z 0 * (r z i)^2 * H z ^ 4 := by
  apply hessian_of_line (smooth_V hz) (b i) ((near_q hz i).mono (V_line z i))
  have d := H_line z i 0 (by simpa using hz)
  have e : b i i = 1 := by simp [b,EuclideanSpace.basisFun_apply]
  have h := (((r_line z i 0 0).const_mul 8).mul (r_line z i i 0)).mul (d.pow 3)
  convert ((d.pow 2).const_mul (2 * b i 0)).sub h using 1
  simp only [Pi.mul_apply,Pi.pow_apply,e,zero_smul,add_zero,Nat.cast_ofNat]
  norm_num only [Nat.reduceSub,pow_one]
  ring

private lemma sum_sq (z : Upper 3) : ∑ i, r z i ^ 2 = q z := by
  simp only [r,q,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

private lemma sum_zero (z : Upper 3) : ∑ i, b i 0 * r z i = r z 0 := by
  simp [b,EuclideanSpace.basisFun_apply,PiLp.single_apply,ite_mul]

private lemma laplace_H {z : Upper 3} (hz : q z ≠ 0) : Δ H z = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis H b]
  simp_rw [hessian_H hz]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_sq]
  norm_num [H]
  field_simp
  ring

private lemma laplace_V {z : Upper 3} (hz : q z ≠ 0) : Δ V z = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis V b]
  simp_rw [hessian_V hz]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Finset.sum_mul, ← Finset.mul_sum, sum_zero,
    ← Finset.sum_mul,← Finset.mul_sum,sum_sq]
  norm_num [H]
  field_simp
  ring

private lemma bound {z : Upper 3} (hz : z ∈ upper 3) :
    0 < H z ∧ 0 < V z ∧ V z ≤ 2 * H z := by
  have hq := q_pos hz
  have hp : 0 < H z := inv_pos.mpr hq
  have ht : 0 ≤ z 0 := hz
  have hr : 0 < r z 0 := by rw [r_zero]; positivity
  refine ⟨hp,by unfold V; positivity,?_⟩
  have hle : r z 0 ≤ q z := by rw [r_zero,q_eq]; linarith [sq_nonneg ‖z‖]
  calc
    V z ≤ 2 * q z * H z ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle zero_le_two) (sq_nonneg _)
    _ = 2 * H z := by unfold H; field_simp

private lemma decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ upper 3, R ≤ ‖z‖ → |H z| < δ ∧ |V z| < δ := by
  refine ⟨2/δ+1,by positivity,fun z hz hR => ?_⟩
  have ht : 0 ≤ z 0 := hz
  have h1 : 2/δ < q z := by rw [q_eq]; nlinarith [sq_nonneg (‖z‖-1)]
  have h2 : 2 * H z < δ := by
    rw [H,← div_eq_mul_inv,div_lt_iff₀ (q_pos hz),mul_comm]
    exact (div_lt_iff₀ hδ).mp h1
  obtain ⟨hp,hv,hle⟩ := bound hz
  rw [abs_of_pos hp, abs_of_pos hv]
  exact ⟨by linarith,hle.trans_lt h2⟩

theorem extension : Extension H V where
  stream := {
    continuous := fun _ hz => (smooth_H (q_pos hz).ne').continuousAt.continuousWithinAt
    harmonic := fun z hz => by
      have hn := (q_pos (show z ∈ upper 3 from (show 0 < z 0 from hz).le)).ne'
      exact ⟨smooth_H hn,(smooth_q.continuous.continuousAt.eventually_ne hn).mono
        (fun _ h => laplace_H h)⟩
    decay := fun δ hδ => by
      obtain ⟨R,hR,hb⟩ := decay hδ
      exact ⟨R,hR,fun z hz ht => (hb z hz ht).1⟩ }
  scalar := {
    continuous := fun _ hz => (smooth_V (q_pos hz).ne').continuousAt.continuousWithinAt
    harmonic := fun z hz => by
      have hn := (q_pos (show z ∈ upper 3 from (show 0 < z 0 from hz).le)).ne'
      exact ⟨smooth_V hn,(smooth_q.continuous.continuousAt.eventually_ne hn).mono
        (fun _ h => laplace_V h)⟩
    decay := fun δ hδ => by
      obtain ⟨R,hR,hb⟩ := decay hδ
      exact ⟨R,hR,fun z hz ht => (hb z hz ht).2⟩ }
  normal := fun y t ht => by
    have hp : (t+1)^2 + ‖y‖^2 ≠ 0 := by positivity
    have hd := (((hasDerivAt_id' t).add_const 1).pow 2).add_const (‖y‖^2)
    simp only [H,q_height,V,r_zero,height_atHeight]
    simpa [Pi.pow_apply,div_eq_mul_inv,inv_pow] using! hd.inv hp
  traceDeriv := fun y => by
    have hp : (0+1 : ℝ)^2 + ‖y‖^2 ≠ 0 := by positivity
    simp only [V,r_zero,height_atHeight,H,q_height]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem boundary_H (y : Space 3) : boundary H y = (1 + ‖y‖^2)⁻¹ := by simp [boundary,H,q_height]
theorem boundary_V (y : Space 3) : boundary V y = 2 * ((1 + ‖y‖^2)⁻¹)^2 := by
  simp [boundary,V,r_zero,H,q_height]

theorem positive (y : Space 3) : 0 < boundary V y :=
  (bound (atHeight_mem le_rfl y)).2.1

theorem smooth_boundary_H : Differentiable ℝ (boundary H) := by
  rw [show boundary H = fun y => (1 + ‖y‖^2)⁻¹ from funext boundary_H]
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun _ => by positivity) : ContDiff ℝ 1 _).differentiable one_ne_zero

theorem smooth_boundary_V : Differentiable ℝ (boundary V) := by
  rw [show boundary V = fun y => 2 * boundary H y ^ 2 from funext (fun y => by rw [boundary_V,boundary_H])]
  exact (differentiable_const 2).mul (smooth_boundary_H.pow 2)

theorem C1_H : ContDiff ℝ 1 (boundary H) := by
  rw [show boundary H = fun y => (1 + ‖y‖^2)⁻¹ from funext boundary_H]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun _ => by positivity)

theorem C1_V : ContDiff ℝ 1 (boundary V) := by
  have he : boundary V = fun y => 2 * boundary H y ^ 2 := by
    funext y
    rw [boundary_V,boundary_H]
  rw [he]
  exact contDiff_const.mul (C1_H.pow 2)

theorem C1_at_origin : ContDiffWithinAt ℝ 1 V (upper 3) (atHeight 0 0) :=
  ((smooth_V (q_pos (atHeight_mem le_rfl 0)).ne').of_le (by norm_num)).contDiffWithinAt

end Sample
end DSQG.Profile.Sheet
