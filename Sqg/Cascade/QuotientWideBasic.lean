/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Floor.Static
public import Sqg.Cascade.Flux
public import Sqg.Floor.Window

/-! # Fifth-order weights for every positive dissipation power -/

@[expose] public section
noncomputable section
namespace DSQG.Cascade.Wide

def w5 (N : ℝ) (k : Mode) := min (radius k) N ^ 5

def v5 (N : ℝ) (k : Mode) := w5 N k / max (radius k) N

def Y5 (N : ℝ) (a : Field) := energy (w5 N) a

def Z5 (N : ℝ) (a : Field) := energy (v5 N) a

def U5 (N : ℝ) (a : Field) := N * Z5 N a

def D5 (β N : ℝ) (a : Field) :=
  energy (fun k => w5 N k * radius k ^ β) a

def G5 (β N : ℝ) (a : Field) :=
  energy (fun k => v5 N k * radius k ^ β) a

theorem w5_nonneg {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ w5 N k :=
  pow_nonneg (le_min (radius_nonneg k) hN) 5

theorem v5_nonneg {N : ℝ} (hN : 0 ≤ N) (k : Mode) : 0 ≤ v5 N k :=
  div_nonneg (w5_nonneg hN k) (hN.trans (le_max_right _ _))

theorem w5_bound {N : ℝ} (hN : 1 ≤ N) (k : Mode) : |w5 N k| ≤ weight 5 k := by
  have h₀ := zero_le_one.trans hN
  rw [abs_of_nonneg (w5_nonneg h₀ k)]
  exact pow_le_pow_left₀ (le_min (radius_nonneg k) h₀)
    ((min_le_left _ _).trans (le_add_of_nonneg_left zero_le_one)) 5

theorem v5_bound {N : ℝ} (hN : 1 ≤ N) (k : Mode) : |v5 N k| ≤ weight 5 k := by
  rw [v5, div_eq_mul_inv, abs_mul]
  have hm : 1 ≤ max (radius k) N := hN.trans (le_max_right _ _)
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hm))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hm)).trans (w5_bound hN k)

theorem Y5_series {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun k => w5 N k * ‖a k‖^2) :=
  ha.energy_series (w5_bound hN)

theorem Z5_series {a : Field} (ha : Rapid a) {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun k => v5 N k * ‖a k‖^2) :=
  ha.energy_series (v5_bound hN)

theorem D5_series {a : Field} (ha : Rapid a) {N β : ℝ} (hN : 1 ≤ N)
    (hb : 0 < β) (hu : β ≤ 1) :
    Summable (fun k => w5 N k * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (w5_bound hN)

theorem G5_series {a : Field} (ha : Rapid a) {N β : ℝ} (hN : 1 ≤ N)
    (hb : 0 < β) (hu : β ≤ 1) :
    Summable (fun k => v5 N k * radius k ^ β * ‖a k‖^2) :=
  ha.loss_series hb hu (v5_bound hN)

theorem Y5_nonneg {N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ Y5 N a :=
  tsum_nonneg fun k => mul_nonneg (w5_nonneg (zero_le_one.trans hN) k) (sq_nonneg _)

theorem Z5_nonneg {N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ Z5 N a :=
  tsum_nonneg fun k => mul_nonneg (v5_nonneg (zero_le_one.trans hN) k) (sq_nonneg _)

theorem D5_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ D5 β N a :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (w5_nonneg (zero_le_one.trans hN) k)
    (Real.rpow_nonneg (radius_nonneg k) β)) (sq_nonneg _)

theorem G5_nonneg {β N : ℝ} (hN : 1 ≤ N) (a : Field) : 0 ≤ G5 β N a :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (v5_nonneg (zero_le_one.trans hN) k)
    (Real.rpow_nonneg (radius_nonneg k) β)) (sq_nonneg _)

theorem Y5_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (fun s => Y5 N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (w5_bound hN)

theorem Z5_cont {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (fun s => Z5 N (f s)) (Set.Icc 0 S) :=
  hf.weighted_continuous hb hu (v5_bound hN)

theorem Y5_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Y5 N (f s)) (2 * (F (w5 N) (f t) - ν * D5 β N (f t))) t :=
  hf.weighted_deriv hb hu (w5_bound hN) ht

theorem Z5_deriv {β ν S t : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) {N : ℝ} (hN : 1 ≤ N) (ht : t ∈ Set.Ioo 0 S) :
    HasDerivAt (fun s => Z5 N (f s)) (2 * (F (v5 N) (f t) - ν * G5 β N (f t))) t :=
  hf.weighted_deriv hb hu (v5_bound hN) ht


end DSQG.Cascade.Wide
