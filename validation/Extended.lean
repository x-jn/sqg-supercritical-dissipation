/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg
open DSQG DSQG.Cascade Filter Topology

example {β ν S : ℝ} {a : Field} {f : History} (hf : Solves β ν a f S)
    (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν) (ha : a ≠ 0) :
    0 < ham (f S) := hf.ham_pos hb hu hn ha (Set.right_mem_Icc.mpr hf.pos.le)

example {ν T : ℝ} {a b : Field} {f : History} (hf : FiniteMaximal target ν a f T)
    (hn : 0 < ν) (h : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hd : ¬ Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun N : ℝ => N * Z N b / normScale target N) atTop atTop :=
  mass_defect_growth hf.1 hf.2.1 (by norm_num [target]) (by norm_num [target]) hn h hd

#print axioms DSQG.Rayleigh.covariance
#print axioms DSQG.Solves.ham_lower
#print axioms DSQG.Solves.rayleigh_rigidity
#print axioms DSQG.Solves.backward_unique
#print axioms DSQG.FiniteMaximal.nonzero_trace
#print axioms DSQG.FiniteMaximal.rayleigh_strict
#print axioms DSQG.FiniteMaximal.trace_not_on_circle
#print axioms DSQG.FiniteMaximal.smooth_trace_growth
#print axioms DSQG.Cascade.Z_lower
#print axioms DSQG.Cascade.Z_trace
#print axioms DSQG.Cascade.critical_trace_obstruction
#print axioms DSQG.Cascade.strong_trace_of_cutoffs
#print axioms DSQG.Cascade.mass_defect_growth

open DSQG DSQG.Cascade DSQG.Cascade.Defect Filter Topology

example {ν T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath} {b : Field}
    (hf : ClassicalFiniteMaximal target ν φ θ T) (ha : SmoothDatum φ)
    (hn : 0 < ν) (h : ∀ k, Tendsto (fun t => coeff (θ t) k) (𝓝[<] T) (𝓝 (b k)))
    (hs : Summable (fun k => radius k * ‖b k‖^2)) :
    Tendsto (fun t => mass (coeff (θ t)-b)) (𝓝[<] T) (𝓝 0) :=
  strong_half (hf.toSpectral ha (by norm_num [target]) (by norm_num [target])) hn h hs

#print axioms DSQG.Cascade.Defect.loss_upper
#print axioms DSQG.Cascade.Defect.lower_slope
#print axioms DSQG.Cascade.Defect.terminal_interval
#print axioms DSQG.Cascade.Defect.reciprocal_series
#print axioms DSQG.Cascade.Defect.growth
#print axioms DSQG.Cascade.Defect.strong_of_subsequence
#print axioms DSQG.Cascade.Defect.strong_of_log_bound
#print axioms DSQG.Cascade.Defect.strong_of_sobolev
#print axioms DSQG.Cascade.Defect.strong_half

example {β ν T : ℝ} {a b : Field} {f : History}
    (hf : FiniteMaximal β ν a f T) (hb : 0 < β) (hu : β ≤ 1) (hn : 0 < ν)
    (h : ∀ k, Tendsto (fun t => f t k) (𝓝[<] T) (𝓝 (b k)))
    (hs : Summable (fun k => radius k ^ ((2-β)/(β+1/2)) * ‖b k‖^2)) :
    Tendsto (fun t => mass (f t-b)) (𝓝[<] T) (𝓝 0) := by
  apply strong_of_sobolev hf hb hu hn h
  rwa [residual_power hb]
open DSQG DSQG.Cascade.Wide Filter Topology

example {ν T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath} {b : Field}
    (hf : ClassicalFiniteMaximal target ν φ θ T) (ha : SmoothDatum φ)
    (hn : 0 < ν) (h : ∀ k, Tendsto (fun t => coeff (θ t) k) (𝓝[<] T) (𝓝 (b k))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * (Endpoint.scale j)^((5:ℝ)/4) ≤ Power.U (1/4) (Endpoint.scale j) b := by
  let σ : Set.Ioc (0:ℝ) target := ⟨1/4,by constructor <;> norm_num [target]⟩
  refine ⟨amplitude σ ν, amplitude_pos σ hn,?_⟩
  have hb : 0 < target := by norm_num [target]
  have hu : target ≤ 1 := by norm_num [target]
  have hd := at_trace (hf.toSpectral ha hb hu) hb hu hn σ h
  rw [show 2*target-σ.val = 5/4 by norm_num [target,σ]] at hd
  exact hd

#print axioms DSQG.Cascade.Wide.wide_flux_bound
#print axioms DSQG.Cascade.Wide.wide_ratio
#print axioms DSQG.Cascade.Wide.smooth
#print axioms DSQG.Cascade.Wide.common_window
#print axioms DSQG.Cascade.Wide.observation_peak
#print axioms DSQG.Cascade.Wide.trace_peak
#print axioms DSQG.Cascade.Wide.pointwise
#print axioms DSQG.Cascade.Wide.at_trace
#print axioms DSQG.Cascade.Wide.Example.real_data
#print axioms DSQG.Cascade.Wide.Example.regular
#print axioms DSQG.Cascade.Wide.Example.square_sum
#print axioms DSQG.Cascade.Wide.Example.original_bound
#print axioms DSQG.Cascade.Wide.Example.smaller_observation
#print axioms DSQG.Cascade.Wide.Example.not_trace
#print axioms DSQG.Cascade.Wide.Example.original_growth
