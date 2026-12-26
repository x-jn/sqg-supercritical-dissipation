/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.Defs

/-!
# A weighted double-sum estimate for closed triads

The proof uses arbitrary finite partial sums. Both square majorants
are summable by the hypotheses, so the estimate also establishes
convergence of the trilinear series.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear
open DSQG.Directed

private theorem third_involution (p q : Mode) : third p (third p q) = q := by
  ext <;> simp [third]

private def exchange : Mode × Mode ≃ Mode × Mode where
  toFun v := (v.1, third v.1 v.2)
  invFun v := (v.1, third v.1 v.2)
  left_inv := by rintro ⟨p,q⟩; simp only [third_involution]
  right_inv := by rintro ⟨p,q⟩; simp only [third_involution]

private theorem tensor {f g : Mode → ℝ} {F G : ℝ}
    (hf : HasSum f F) (hg : HasSum g G) (hf₀ : ∀ k, 0 ≤ f k) (hg₀ : ∀ k, 0 ≤ g k) :
    HasSum (fun v : Mode × Mode => f v.1 * g v.2) (F * G) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf₀ hg₀)

private theorem partial_le {f : Mode × Mode → ℝ} {F : ℝ}
    (hf : HasSum f F) (hf₀ : ∀ v, 0 ≤ f v) (s : Finset (Mode × Mode)) :
    ∑ v ∈ s, f v ≤ F :=
  (hf.summable.sum_le_tsum s (fun v _ => hf₀ v)).trans_eq hf.tsum_eq

/-- The two Cauchy–Schwarz factors have squared sums equal to D Z
and at most 4 E Z, respectively. The exchange of the second and
third modes in the latter factor is a bijection. -/
theorem schur {b r c : Mode → ℝ} {D E Z : ℝ} (hb : ∀ k, 0 ≤ b k)
    (hr : ∀ k, 0 ≤ r k) (hc : ∀ k, 0 ≤ c k)
    (ht : ∀ p q, r q ≤ 2 * (r p + r (third p q)))
    (hd : HasSum (fun k => c k ^ 2) D) (he : HasSum (fun k => b k ^ 2) E)
    (hz : HasSum (fun k => b k ^ 2 * r k) Z) :
    ∃ S : ℝ, HasSum (fun v : Mode × Mode =>
      c v.1 * (b v.1 * b v.2 * b (third v.1 v.2)) * r v.2) S ∧
      S ≤ 2 * Real.sqrt D * Real.sqrt E * Z := by
  have hn (k : Mode) := mul_nonneg (sq_nonneg (b k)) (hr k)
  have hD : 0 ≤ D := (tsum_nonneg (fun k => sq_nonneg (c k))).trans_eq hd.tsum_eq
  have hE : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg (b k))).trans_eq he.tsum_eq
  have hZ : 0 ≤ Z := (tsum_nonneg hn).trans_eq hz.tsum_eq
  let X (v : Mode × Mode) := c v.1 * b v.2 * Real.sqrt (r v.2)
  let Y (v : Mode × Mode) := b v.1 * b (third v.1 v.2) * Real.sqrt (r v.2)
  let G (v : Mode × Mode) := 2 * (b v.1 ^ 2 * r v.1 * b (third v.1 v.2) ^ 2 +
    b v.1 ^ 2 * (b (third v.1 v.2) ^ 2 * r (third v.1 v.2)))
  have hx : HasSum (fun v => X v ^ 2) (D * Z) := by
    apply (tensor hd hz (fun _ => sq_nonneg _) hn).congr_fun
    intro v
    unfold X
    rw [mul_pow,mul_pow,Real.sq_sqrt (hr _)]
    ring
  have hg : HasSum G (2 * (Z * E + E * Z)) := by
    have h₁ := tensor hz he hn (fun _ => sq_nonneg _)
    have h₂ := tensor he hz (fun _ => sq_nonneg _) hn
    exact (exchange.hasSum_iff.mpr (h₁.add h₂)).mul_left 2
  have hy (v : Mode × Mode) : Y v ^ 2 ≤ G v := by
    unfold Y G
    rw [mul_pow,mul_pow,Real.sq_sqrt (hr _)]
    refine (mul_le_mul_of_nonneg_left (ht v.1 v.2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
    ring
  have hxy : 0 ≤ (fun v => X v * Y v) := fun v =>
    mul_nonneg (mul_nonneg (mul_nonneg (hc _) (hb _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (hb _) (hb _)) (Real.sqrt_nonneg _))
  have hbound (s : Finset (Mode × Mode)) :
      (∑ v ∈ s, X v * Y v) ≤ 2 * Real.sqrt D * Real.sqrt E * Z := by
    have hs : ∑ v ∈ s, Y v ^ 2 ≤ 2 * (Z * E + E * Z) :=
      (Finset.sum_le_sum (fun v _ => hy v)).trans
        (partial_le hg (fun v => (sq_nonneg _).trans (hy v)) s)
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ v ∈ s, X v ^ 2) * (∑ v ∈ s, Y v ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s X Y
      _ ≤ (D * Z) * (2 * (Z * E + E * Z)) :=
        mul_le_mul (partial_le hx (fun _ => sq_nonneg _) s) hs
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (mul_nonneg hD hZ)
      _ = _ := by
        rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hD,Real.sq_sqrt hE]
        ring
  have hsum := summable_of_sum_le hxy hbound
  refine ⟨_,?_,hsum.tsum_le_of_sum_le hbound⟩
  apply hsum.hasSum.congr_fun
  intro v
  symm
  unfold X Y
  calc
    _ = c v.1 * (b v.1 * b v.2 * b (third v.1 v.2)) * (Real.sqrt (r v.2)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hr _)]

end DSQG.Shear
