/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Defs

/-!
# Pairing the two input frequencies of the cutoff commutator

The two inputs of length one carry no cutoff weight. Their signed sum must
be taken before an absolute value. On all other pairs the output gain in
the commutator supplies the small factor in the gradient kernel.
-/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint.FluxData

def amplitude (N : ℝ) (a : Field) (k : Mode) : ℝ := cap N k * ‖a k‖

def action (N : ℝ) (a : Field) (k p : Mode) : ℝ :=
  cap N k * (cap N k - cap N (k-p)) * pair (a k) (interaction a a k p)

def charge (N : ℝ) (a : Field) (k p : Mode) : ℝ :=
  amplitude N a k ^ 2 * (kernel (radius k) p * ‖a p‖)

def budget (N : ℝ) (a : Field) (k p : Mode) : ℝ :=
  (charge N a k p + charge N a (k-p) p) + (charge N a k (k-p) + charge N a p (k-p))

lemma budget_symm (N : ℝ) (a : Field) (k p : Mode) :
    budget N a k (k-p) = budget N a k p := by
  rw [budget, sub_sub_cancel, budget, add_comm]

lemma cap_zero {k : Mode} (hk : radius k ≤ 1) (N : ℝ) : cap N k = 0 := by
  rw [cap, max_eq_left ((min_le_left (radius k) N).trans hk), one_pow, sub_self]

/-- If both inputs have length at most one, they either include the zero
mode or have the same length. The latter fact makes the symbol antisymmetric. -/
lemma low_cancel (N : ℝ) {a : Field} (hr : RealMeanZero a) {k p : Mode}
    (h : max (radius p) (radius (k-p)) ≤ 1) :
    action N a k p + action N a k (k-p) = 0 := by
  obtain ⟨hp,hq⟩ := max_le_iff.mp h
  have he : interaction a a k (k-p) = -interaction a a k p := by
    unfold interaction
    rw [sub_sub_cancel]
    by_cases h₁ : p = 0
    · simp [h₁, hr.1]
    by_cases h₂ : k-p = 0
    · simp [h₂, hr.1]
    have h₃ := le_antisymm hp (one_le_radius h₁)
    have h₄ := le_antisymm hq (one_le_radius h₂)
    have hw : wedge (k-p) p = -wedge p (k-p) := by unfold wedge; ring
    simp only [coupling, hw, h₃, h₄, div_one, Complex.ofReal_neg]
    ring
  unfold action
  rw [sub_sub_cancel, cap_zero hp, cap_zero hq, he]
  simp only [pair, mul_neg, Complex.neg_re, add_neg_cancel]

private lemma kernel_full {r s : Mode} (hs : radius s ≤ radius r) :
    kernel (radius r) s = radius s := by
  unfold kernel
  rcases (radius_nonneg s).eq_or_lt with hz|hpos
  · simp [← hz]
  refine min_eq_left ((le_div_iff₀ hpos).mpr ?_)
  rw [← sq]
  exact pow_le_pow_left₀ hpos.le hs 2

/-- The squared output gain pays for all high frequencies in the kernel. -/
private lemma kernel_gain {r s k : Mode} (hr : 0 < radius r)
    (hs : radius s ≤ radius r) :
    radius s * (min 1 (radius k / radius r))^2 ≤ kernel (radius k) s := by
  let τ := min 1 (radius k / radius r)
  have hτ : 0 ≤ τ := le_min zero_le_one (div_nonneg (radius_nonneg k) hr.le)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hx : radius s * τ ≤ radius k := by
    calc
      _ ≤ radius r * τ := mul_le_mul_of_nonneg_right hs hτ
      _ ≤ radius k := by rw [mul_comm]; exact (le_div_iff₀ hr).mp (min_le_right _ _)
  refine le_min (mul_le_of_le_one_right (radius_nonneg _)
    (pow_le_one₀ hτ hτ₁)) ?_
  rcases (radius_nonneg s).eq_or_lt with hz|hpos
  · simp [← hz]
  rw [le_div_iff₀ hpos]
  calc
    _ = (radius s * τ)^2 := by unfold τ; ring
    _ ≤ radius k ^ 2 := pow_le_pow_left₀ (mul_nonneg hpos.le hτ) hx 2

/-- Place the smaller input in the kernel. Each square is then paired with
the gradient at its own frequency, even when the output is very small. -/
lemma ordered_charge (N : ℝ) (a : Field) {r s k : Mode} (hr : 0 < radius r)
    (hs : radius s ≤ radius r) :
    (1024 * cap N r * radius s * min 1 (radius k / radius r)) *
        (amplitude N a k * ‖a s‖ * ‖a r‖) ≤
      512 * (charge N a k s + charge N a r s) := by
  let τ := min 1 (radius k / radius r)
  have h₁ := mul_le_mul_of_nonneg_left
    (two_mul_le_add_sq (τ * amplitude N a k) (amplitude N a r))
    (mul_nonneg (radius_nonneg s) (norm_nonneg (a s)))
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (kernel_gain (k := k) hr hs) (norm_nonneg (a s)))
    (sq_nonneg (amplitude N a k))
  rw [charge, charge, kernel_full hs]
  change radius s * ‖a s‖ * (2 * (τ * amplitude N a k) * amplitude N a r) ≤ _ at h₁
  unfold amplitude at *
  unfold τ at *
  linarith only [h₁,h₂]

end DSQG.Endpoint.FluxData
