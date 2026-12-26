/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Endpoint.Defs

/-! # Geometry of the truncated symbol and its transport commutator -/

@[expose] public section
noncomputable section
namespace DSQG.Endpoint

theorem cap_nonneg (N : ℝ) (k : Mode) : 0 ≤ cap N k :=
  sub_nonneg.mpr (one_le_pow₀ (le_max_left _ _))

theorem cap_le (N : ℝ) (k : Mode) : cap N k ≤ weight 5 k := by
  unfold cap weight
  refine (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀
    (zero_le_one.trans (le_max_left _ _)) (max_le ?_ ?_) 5)
  · exact le_add_of_nonneg_right (radius_nonneg k)
  · exact (min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)

theorem cap_le_scale {N : ℝ} (hN : 1 ≤ N) (k : Mode) : cap N k ≤ N^5 := by
  unfold cap
  exact (sub_le_self _ zero_le_one).trans
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le hN (min_le_right _ _)) 5)

/-- There is a gap between the first and all higher lattice shells. -/
theorem cap_floor {N : ℝ} (hN : 2 ≤ N) {k : Mode} (hk : 1 < radius k) :
    (min (radius k) N)^5 ≤ 2 * cap N k := by
  have hsq : 1 < radius k^2 := by nlinarith
  rw [radius_sq] at hsq
  have hi : 1 < k.1 ^ 2 + k.2 ^ 2 := by exact_mod_cast hsq
  have h2 : 2 ≤ radius k^2 := by
    rw [radius_sq]
    exact_mod_cast (show (2 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 by omega)
  have h1 : 1 ≤ min (radius k) N := le_min hk.le (by linarith)
  have hmin : 2 ≤ (min (radius k) N)^2 := by
    rcases le_total (radius k) N with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      nlinarith
  rw [cap, max_eq_right h1]
  have h5 := hmin.trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 5))
  linarith

theorem kernel_nonneg (R : ℝ) (p : Mode) : 0 ≤ kernel R p :=
  le_min (radius_nonneg p) (div_nonneg (sq_nonneg R) (radius_nonneg p))

theorem kernel_le (R : ℝ) (p : Mode) : kernel R p ≤ radius p := min_le_left _ _

theorem scale_ge (j : ℕ) : 1 ≤ scale j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem scale_succ (j : ℕ) : scale (j + 1) = 2 * scale j := by
  rw [scale, scale, pow_succ, mul_comm]


private lemma clippedBound {N M x : ℝ} (hN : 2 ≤ N) (hM : 1 < M) (hx : x ≤ 2 * M) :
    max 1 (min x N) ≤ 2 * min M N := by
  have h1 : 1 ≤ min M N := le_min hM.le (by linarith)
  refine max_le (by linarith) ?_
  rcases le_total M N with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hx
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

private lemma clippedLe {N x y r : ℝ} (hr : 0 ≤ r) (h : x ≤ y + r) :
    max 1 (min x N) ≤ max 1 (min y N) + r := by
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hr)) ?_
  rcases le_total y N with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans (h.trans (add_le_add_left (le_max_right _ _) _))
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right hr))

/-- For a low advecting frequency, the capped symbol only changes in a
relative boundary layer. Far above the cutoff it is exactly constant. -/
private lemma clippedDiff {N x p q : ℝ} (hN : 2 ≤ N) (hp : 0 ≤ p)
    (h : x ≤ p + q) (h' : q ≤ p + x) :
    |max 1 (min x N) - max 1 (min q N)| * max p q ≤ 2 * min (max p q) N * p := by
  have hM := le_max_left p q
  have hMq := le_max_right p q
  have hM0 := hp.trans hM
  by_cases hscale : max p q ≤ 2 * N
  · have hd : |max 1 (min x N) - max 1 (min q N)| ≤ p := by
      rw [abs_sub_le_iff]
      constructor
      · linarith only [clippedLe (N := N) hp (show x ≤ q + p by linarith)]
      · linarith only [clippedLe (N := N) hp (show q ≤ x + p by linarith)]
    have hm : max p q ≤ 2 * min (max p q) N := by
      rcases le_total (max p q) N with he | he
      · rw [min_eq_left he]
        linarith
      · rwa [min_eq_right he]
    rw [mul_comm (2 * _)]
    exact mul_le_mul hd hm hM0 hp
  rw [min_eq_right (show N ≤ max p q by linarith)]
  by_cases hlarge : max p q ≤ 2 * p
  · have hu (t : ℝ) : max 1 (min t N) ≤ N :=
      max_le (by linarith) (min_le_right _ _)
    have hl (t : ℝ) : 1 ≤ max 1 (min t N) := le_max_left _ _
    have hd : |max 1 (min x N) - max 1 (min q N)| ≤ N := by
      rw [abs_sub_le_iff]
      constructor <;> linarith only [hu x, hu q, hl x, hl q]
    exact (mul_le_mul hd hlarge hM0 (by linarith : 0 ≤ N)).trans_eq (by ring)
  have he : max p q = q := max_eq_right (by
    rcases le_total p q with hpq | hpq
    · exact hpq
    · rw [max_eq_left hpq] at hlarge
      linarith)
  rw [he] at hscale hlarge
  rw [min_eq_right (show N ≤ x by linarith), min_eq_right (show N ≤ q by linarith),
      sub_self, abs_zero, zero_mul]
  exact mul_nonneg (by linarith) hp

private lemma fifthDiff {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hux : x ≤ 2*d) (huy : y ≤ 2*d) :
    |(x^5 - 1) - (y^5 - 1)| ≤ |x-y| * (80 * d^4) := by
  rw [show (x^5 - 1) - (y^5 - 1) = x^5 - y^5 by ring]
  refine (abs_pow_sub_pow_le x y 5).trans ?_
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  have hm : max x y ≤ 2*d := max_le hux huy
  calc
    _ ≤ |x-y| * (↑(5:ℕ) : ℝ) * (2*d)^(5-1 : ℕ) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hx.trans (le_max_left _ _)) hm _) (by positivity)
    _ = |x-y| * (80 * d^4) := by norm_num; ring

private lemma capVariation {N : ℝ} (hN : 2 ≤ N) (p q : Mode)
    (h : 1 < max (radius p) (radius q)) :
    |cap N (p+q) - cap N q| * max (radius p) (radius q) ≤
      1024 * cap N (if radius p ≤ radius q then q else p) * radius p := by
  let M := max (radius p) (radius q)
  let d := min M N
  let x := max 1 (min (radius (p+q)) N)
  let y := max 1 (min (radius q) N)
  let z := if radius p ≤ radius q then q else p
  have hp : radius p ≤ M := le_max_left _ _
  have hq : radius q ≤ M := le_max_right _ _
  have hM : 1 < M := h
  have hz : radius z = M := by
    dsimp only [z, M]
    split
    · exact (max_eq_right (by assumption)).symm
    · exact (max_eq_left (le_of_not_ge (by assumption))).symm
  have hd5 : d^5 ≤ 2 * cap N z := by
    have hc := cap_floor hN (show 1 < radius z by rwa [hz])
    rwa [hz] at hc
  have htri : radius q ≤ radius p + radius (p+q) := by
    simpa using radius_add_le (-p) (p+q)
  have hx : x ≤ 2 * d := clippedBound hN hM (by linarith only [hp, hq, radius_add_le p q])
  have hy : y ≤ 2 * d := clippedBound hN hM (by linarith only [hq, hM])
  have hvar : |x-y| * M ≤ 2*d*radius p :=
    clippedDiff hN (radius_nonneg p) (radius_add_le p q) htri
  have hx0 : 0 ≤ x := zero_le_one.trans (le_max_left _ _)
  have hy0 : 0 ≤ y := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ |x-y| * (80 * d^4) * M :=
        mul_le_mul_of_nonneg_right (fifthDiff hx0 hy0 hx hy) (zero_le_one.trans hM.le)
    _ = |x-y| * M * (80*d^4) := by ring
    _ ≤ 2*d*radius p * (80*d^4) := mul_le_mul_of_nonneg_right hvar (by positivity)
    _ = 160*d^5 * radius p := by ring
    _ ≤ 1024 * cap N z * radius p :=
      mul_le_mul_of_nonneg_right (by linarith only [hd5, cap_nonneg N z]) (radius_nonneg p)

private lemma couplingAngular (p q : Mode) (h : 1 < max (radius p) (radius q)) :
    radius p * |coupling p q| ≤ max (radius p) (radius q) * min (radius p) (radius q) *
      min 1 (radius (p+q) / max (radius p) (radius q)) := by
  let M := max (radius p) (radius q)
  let m := min (radius p) (radius q)
  have hM : 0 < M := zero_lt_one.trans h
  have hraw : radius p * |coupling p q| = |wedge p q| := by
    by_cases hp : p = 0
    · simp [hp, wedge]
    have hr : 0 < radius p := zero_lt_one.trans_le (one_le_radius hp)
    rw [coupling, abs_div, abs_of_pos hr, mul_comm, div_mul_cancel₀ _ hr.ne']
  rw [hraw]
  have hu : |wedge p q| ≤ M * m := by
    refine (abs_wedge_le p q).trans_eq ?_
    exact (max_mul_min _ _).symm
  have hv : |wedge p q| ≤ m * radius (p+q) := by
    unfold m
    rcases le_total (radius p) (radius q) with h | h
    · have he : wedge p q = wedge p (p+q) := by simp [wedge]; ring
      rw [min_eq_left h, he]
      exact abs_wedge_le p (p+q)
    · have he : wedge p q = wedge (p+q) q := by simp [wedge]; ring
      rw [min_eq_right h, he, mul_comm]
      exact abs_wedge_le (p+q) q
  rcases le_total 1 (radius (p+q) / M) with hs | hs
  · rw [min_eq_left hs, mul_one]
    exact hu
  · rw [min_eq_right hs]
    refine hv.trans_eq ?_
    change m * radius (p+q) = M * m * (radius (p+q) / M)
    rw [mul_comm M m, mul_assoc, mul_div_cancel₀ _ hM.ne']

/-- A capped frequency increment, with an extra angular gain when two large
frequencies return to a much smaller output. -/
theorem cap_comm {N : ℝ} (hN : 2 ≤ N) (p q : Mode) (h : 1 < max (radius p) (radius q)) :
    |cap N (p+q) - cap N q| * |coupling p q| ≤
      1024 * cap N (if radius p ≤ radius q then q else p) *
        min (radius p) (radius q) * min 1 (radius (p+q) / max (radius p) (radius q)) := by
  let M := max (radius p) (radius q)
  let A := 1024 * cap N (if radius p ≤ radius q then q else p)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (cap_nonneg _ _)
  apply le_of_mul_le_mul_left _ (show 0 < M from zero_lt_one.trans h)
  calc
    _ = |cap N (p+q) - cap N q| * M * |coupling p q| := by ring
    _ ≤ A * radius p * |coupling p q| :=
          mul_le_mul_of_nonneg_right (capVariation hN p q h) (abs_nonneg _)
    _ = A * (radius p * |coupling p q|) := mul_assoc _ _ _
    _ ≤ A * (M * min (radius p) (radius q) * min 1 (radius (p+q) / M)) :=
          mul_le_mul_of_nonneg_left (couplingAngular p q h) hA
    _ = M * (A * min (radius p) (radius q) * min 1 (radius (p+q) / M)) := by ring

end DSQG.Endpoint
