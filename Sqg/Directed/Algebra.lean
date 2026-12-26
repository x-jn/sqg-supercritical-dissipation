/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Directed.Defs
import Mathlib.Tactic.FieldSimp

/-!
# A signed kernel for the transfer of the third Sobolev moment

After ordering the two larger radii, convexity gives the sign of the
determinant. Only the forward part of the real phase is needed in the
upper bound. The two larger amplitudes enter symmetrically.
-/

@[expose] public section
noncomputable section
namespace DSQG.Directed

private lemma sixth_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    6 * a^5 * (b-a) ≤ b^6 - a^6 := by
  rw [← sub_nonneg, show b^6 - a^6 - 6*a^5*(b-a) =
    (b-a)^2 * (5*a^4 + 4*a^3*b + 3*a^2*b^2 + 2*a*b^3 + b^4) by ring]
  positivity

private lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    6 * (1+a)^5 * (b-a) ≤ W b - W a := by
  simpa only [W, add_sub_add_left_eq_sub] using sixth_tangent
    (show 0 ≤ 1 + a by positivity) (show 0 ≤ 1 + b by positivity)

private lemma scaled {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    determinant x y z * (x*y*z) =
      (W z - W y) * (y-x) * z - (W y - W x) * (z-y) * x := by
  unfold determinant
  field_simp
  ring

/-- No division by a gap between radii is used. In particular this
estimate includes the diagonal of the two larger radii. -/
private lemma ordered_bounds {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y ≤ z) :
    0 ≤ determinant x y z ∧
      determinant x y z * (x*y*z) ≤ 6 * (1+z)^5 * (z-y) * (y-x) * z := by
  have hy := hx.trans hxy
  have hz := hy.trans_le hyz
  have h₁ := sub_nonneg.mpr hxy.le
  have h₂ := sub_nonneg.mpr hyz
  have hw₁ : 0 ≤ W y - W x := le_trans (by positivity) (tangent hx hy)
  have hw₂ : 0 ≤ W z - W y := le_trans (by positivity) (tangent hy hz)
  have hbase : (W y - W x) * (z-y) ≤ (W z - W y) * (y-x) := by
    linarith only [mul_le_mul_of_nonneg_right (tangent hy hx) h₂,
      mul_le_mul_of_nonneg_right (tangent hy hz) h₁]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < x*y*z by positivity)
    rw [zero_mul, scaled hx hy hz]
    exact sub_nonneg.mpr (mul_le_mul hbase (hxy.le.trans hyz) hx.le (mul_nonneg hw₂ h₁))
  · have ht : W z - W y ≤ 6 * (1+z)^5 * (z-y) := by linarith only [tangent hz hy]
    rw [scaled hx hy hz]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg hw₁ h₂) hx.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht h₁) hz.le)

/-- The triangle inequalities imply comparability of the larger radii.
The factor eight here is halved by the quadratic inequality. -/
private lemma pair_bound {y z b c : ℝ} (hz : 0 < z) (h : z ≤ 2*y)
    (hb : 0 < b) (hc : 0 < c) :
    (1+z)^5 * z * b * c ≤ 4 * (W y * b^2 + W z * c^2) := by
  have hp : (1+z)^3 ≤ (2*(1+y))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [h]) 3
  have hu : (1+z)^5 * z ≤ 8 * (1+y)^3 * (1+z)^3 := by
    calc
      _ ≤ (1+z)^5 * (1+z) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = (1+z)^3 * (1+z)^3 := by ring
      _ ≤ (2*(1+y))^3 * (1+z)^3 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 8 * (1+y)^3 * (1+z)^3 * b * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hb.le) hc.le
    _ ≤ _ := by
      unfold W
      linarith only [sq_nonneg ((1+y)^3*b - (1+z)^3*c)]

private lemma ordered {x y z d b c : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y ≤ z)
    (h : z ≤ x+y) (hb : 0 < b) (hc : 0 < c) :
    determinant x y z * d ≤ (W y * b^2 + W z * c^2) * kernel x y z d b c := by
  have hy := hx.trans hxy
  have hz := hy.trans_le hyz
  have hxz := hxy.trans_le hyz
  obtain ⟨h0,hupper⟩ := ordered_bounds hx hxy hyz
  have hpair := pair_bound (y := y) hz (by linarith only [h,hxy]) hb hc
  have hphase : (z-y) * max 0 d = max 0 ((z-y)*d) := by
    rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr hyz), mul_zero]
  have hgap := sub_nonneg.mpr hxy.le
  have hforward : 0 ≤ max 0 d := le_max_left _ _
  have hp := mul_nonneg (sub_nonneg.mpr hyz) hforward
  rw [kernel, ite_eq_left ⟨hx,hxy,hxz,hb,hc⟩, min_eq_left hyz, max_eq_right hyz]
  apply le_of_mul_le_mul_right _ (show 0 < x*y*z*b*c by positivity)
  calc
    _ ≤ determinant x y z * max 0 d * (x*y*z*b*c) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h0) (by positivity)
    _ = (determinant x y z * (x*y*z)) * (max 0 d*b*c) := by ring
    _ ≤ (6 * (1+z)^5 * (z-y) * (y-x) * z) * (max 0 d*b*c) :=
      mul_le_mul_of_nonneg_right hupper (by positivity)
    _ = 6 * ((1+z)^5*z*b*c) * ((y-x) * ((z-y)*max 0 d)) := by ring
    _ ≤ 6 * (4 * (W y*b^2 + W z*c^2)) * ((y-x) * ((z-y)*max 0 d)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair (by norm_num))
        (mul_nonneg hgap hp)
    _ = _ := by
      rw [hphase]
      field_simp
      ring

/-- Signed transfer is bounded by the sum of the two mode energies
times the same nonnegative charge, independently of their order. -/
theorem kernel_dominates {x y z d b c : ℝ} (hx : 0 < x) (hy : x < y) (hz : x < z)
    (h1 : z ≤ x+y) (h2 : y ≤ x+z) (hb : 0 < b) (hc : 0 < c) :
    determinant x y z * d ≤ (W y * b^2 + W z * c^2) * kernel x y z d b c := by
  rcases le_total y z with h | h
  · exact ordered hx hy h h1 hb hc
  · have hs : kernel x z y (-d) c b = kernel x y z d b c := by
      rw [kernel, kernel, ite_eq_left ⟨hx,hz,hy,hc,hb⟩, ite_eq_left ⟨hx,hy,hz,hb,hc⟩,
        min_comm z y, max_comm z y, show (y-z)*(-d) = (z-y)*d by ring,
        mul_right_comm (x * max y z) c b]
    have hd : determinant x z y * (-d) = determinant x y z * d := by
      unfold determinant
      ring
    have hu := ordered (d := -d) hx hz h h2 hc hb
    rw [hd, hs, add_comm (W z * c^2)] at hu
    exact hu

end DSQG.Directed
