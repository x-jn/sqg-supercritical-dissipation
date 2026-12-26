/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Barrier
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison on a time window and the last level crossing -/

@[expose] public section
noncomputable section
namespace DSQG.Floor
open Set

/-- Multiplying by the squared elapsed time removes the initial value.
The differential inequality is needed only at positive interior contacts. -/
theorem window_bound {Y : ℝ → ℝ} {A K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hc : ContinuousOn Y (Icc 0 (1/A)))
    (hd : ∀ t ∈ Ioo 0 (1/A), (A*t)^2 * Y t = K →
      ∃ d, HasDerivAt Y d t ∧ d ≤ (A - 4 * A / (A*t)) * Y t) :
    Y (1/A) ≤ K := by
  let E (s : ℝ) := (A*s) * (A*s) * Y s
  have hx : ContinuousOn (fun s => A*s) (Icc 0 (1/A)) :=
    continuousOn_const.mul continuousOn_id
  have he : ContinuousOn E (Icc 0 (1/A)) := (hx.mul hx).mul hc
  have hi : E 0 < K := by simpa only [E,mul_zero,zero_mul] using hK
  have h : E (1/A) ≤ K := by
    refine barrier (div_pos one_pos hA) he hi ?_
    intro t ht hcontact
    change (A*t)*(A*t)*Y t = K at hcontact
    have hx0 := mul_pos hA ht.1
    have hx1 : A*t < 1 := (lt_div_iff₀' hA).mp ht.2
    have hy : 0 < Y t := pos_of_mul_pos_right
      (show 0 < (A*t)*(A*t)*Y t from hcontact.symm ▸ hK) (mul_pos hx0 hx0).le
    obtain ⟨d,hder,hdle⟩ := hd t ht (by simpa only [sq] using hcontact)
    have hlin : HasDerivAt (fun s => A*s) A t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul A
    refine ⟨_,(hlin.mul hlin).mul hder,?_⟩
    calc
      _ ≤ (A*(A*t) + (A*t)*A) * Y t +
          (A*t)*(A*t) * ((A - 4*A/(A*t)) * Y t) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdle (mul_pos hx0 hx0).le) _
      _ = A * (A*t) * (A*t - 2) * Y t := by
        field_simp [ht.1.ne']
        ring
      _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hA hx0)
        (by linarith only [hx1])) hy
  simpa only [E,mul_div_cancel₀ _ hA.ne',one_mul] using h

/-- The last contact precedes the endpoint and starts a closed interval
on which the function stays below or at the level. -/
theorem last_crossing {E : ℝ → ℝ} {u t B : ℝ} (hu : u ≤ t) (hc : ContinuousOn E (Icc u t))
    (ht : E t < B) (h : ∃ s ∈ Icc u t, B < E s) :
    ∃ s ∈ Ico u t, E s = B ∧ ∀ r ∈ Icc s t, E r ≤ B := by
  obtain ⟨v,hv,hvB⟩ := h
  rcases hu.eq_or_lt with rfl | _
  · have he := le_antisymm hv.2 hv.1
    exact (ht.not_ge (he ▸ hvB.le)).elim
  let A := {r | r ∈ Icc u t ∧ B ≤ E r}
  have hclosed : IsClosed A := isClosed_Icc.isClosed_le continuousOn_const hc
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ hr => hr.1)
  obtain ⟨s,hs,hmax⟩ := hk.exists_isGreatest ⟨v,hv,hvB.le⟩
  have hst : s < t := hs.1.2.lt_of_ne (fun hst => ht.not_ge (hst ▸ hs.2))
  have he : E s = B := by
    apply le_antisymm _ hs.2
    by_contra! hgt
    obtain ⟨r,hr,hrB⟩ := intermediate_value_Ioo' hst.le
      (hc.mono (Icc_subset_Icc_left hs.1.1)) (show B ∈ Ioo (E t) (E s) from ⟨ht,hgt⟩)
    exact hr.1.not_ge (hmax ⟨⟨hs.1.1.trans hr.1.le,hr.2.le⟩,hrB.ge⟩)
  refine ⟨s,⟨hs.1.1,hst⟩,he,?_⟩
  intro r hr
  by_contra! hgt
  have hrs := hmax (show r ∈ A from ⟨⟨hs.1.1.trans hr.1,hr.2⟩,hgt.le⟩)
  exact hgt.ne (he.symm.trans (congrArg E (le_antisymm hr.1 hrs)))

end DSQG.Floor
