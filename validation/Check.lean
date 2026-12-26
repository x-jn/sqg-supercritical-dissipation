/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

import Sqg
import Solution

open PeriodicSQG Set Filter Topology

/-- A genuine family for the fixed exponent, with an initially missing mode. -/
example (ν M : ℝ) (hn : 0 < ν) (hM : 0 < M) :
    ∃ n : ℤ, 2 ≤ n ∧ ∀ R H : ℝ, 1 ≤ R → 0 < H → ∃ φ θ,
      admissible φ ∧ globalSolution (3/4) ν φ θ ∧ M^2 < mass (fourier φ) ∧
      H^2 < ∑' k, (if R < r k then (r k ^ (2-(3:ℝ)/4))^2 else 0) * ‖fourier φ k‖^2 ∧
      fourier φ (1,n) = 0 ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), fourier (θ t) (1,n) ≠ 0) := by
  obtain ⟨B,_,h⟩ := largeData (3/4) ν (by norm_num) (by norm_num) hn
  obtain ⟨_,_,n,_,_,hn',hh⟩ := h M hM
  refine ⟨n,hn',fun R H hR hH => ?_⟩
  obtain ⟨φ,ha,_,_,hm,_,ht,hz,θ,hθ,he⟩ := hh R H hR hH
  exact ⟨φ,θ,ha,hθ,hm,ht,hz,he⟩

/-- A regular terminal Fourier trace rules out finite failure at β = 3/4. -/
example {ν T : ℝ} {φ : X → ℝ} {θ : Path} {b : K → ℂ} (hn : 0 < ν)
    (ha : admissible φ) (hs : Summable (fun k => slowWeight (3/4) k * ‖b k‖^2))
    (ht : ∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) :
    ¬ firstFailure (3/4) ν φ θ T := by
  intro hf
  obtain ⟨_,_,h⟩ := alternative ν hn
  obtain ⟨_,_,_,c,_,hc,_,hd⟩ := (h (3/4) le_rfl (by norm_num) φ ha).2 T θ hf
  have hh : b = c := funext fun k => tendsto_nhds_unique (ht k) (hc k)
  exact hd (hh ▸ hs)

example {ν B L : ℝ} {φ : X → ℝ} (hn : 0 < ν) (ha : admissible φ)
    (hi : neighborhood (3/4) ν B L (fourier φ)) :
    ∃ θ, globalSolution (3/4) ν φ θ :=
  stability (3/4) ν (by norm_num) (by norm_num) hn φ ha B L hi

#print axioms PeriodicSQG.alternative
#print axioms PeriodicSQG.stability
#print axioms PeriodicSQG.largeData
#print axioms DSQG.local_theory
#print axioms DSQG.continuation
#print axioms DSQG.FiniteMaximal.blowup
#print axioms DSQG.finiteMaximal_scale_iff
#print axioms DSQG.goalA_iff_classical
#print axioms DSQG.goalB_iff_classical
#print axioms DSQG.ClassicalSolves.energy_equality
#print axioms DSQG.Solves.max_principle
#print axioms DSQG.Cascade.concentration
#print axioms DSQG.Cascade.mass_defect_growth
#print axioms DSQG.Floor.pointwise
#print axioms DSQG.Floor.terminal
#print axioms DSQG.Floor.Weighted.terminal_all
#print axioms DSQG.Floor.Weighted.truncated_divergence
#print axioms DSQG.Floor.Weighted.loglog_rate
#print axioms DSQG.Endpoint.global_of_critical
#print axioms DSQG.large_critical_global
#print axioms DSQG.LinearReference.classical_neighborhood
#print axioms DSQG.problemA_iff_certifiedGrowth
#print axioms DSQG.problemB_iff_no_certificates

/-- An unsynchronized observation at a power below 1/2. -/
example {ν T : ℝ} {φ : X → ℝ} {θ : Path} (hn : 0 < ν) (ha : admissible φ)
    (hf : firstFailure (1/8) ν φ θ T) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hm : Antitone g) (hd : ¬ Summable g) :
    Tendsto (fun p : ℝ × ℕ => observed (1/8) g p.2 (fourier (θ p.1)))
      ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop := by
  obtain ⟨_,_,_,_,_,_,h⟩ := allPowers (1/8) ν (by norm_num) (by norm_num) hn
  exact (h φ ha T θ hf).2.2.2 g hg hm hd

#print axioms PeriodicSQG.allPowers
#print axioms DSQG.Power.concentration
#print axioms DSQG.Power.smooth_window
#print axioms DSQG.Power.pointwise
#print axioms DSQG.Power.rates
#print axioms DSQG.Power.terminal
#print axioms DSQG.Power.independent_cutoffs

section Besov
open DSQG

example {ν T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath}
    (hf : ClassicalFiniteMaximal (3/4) ν φ θ T)
    (ha : SmoothDatum φ) (hn : 0 < ν) :
    ∀ᶠ t in 𝓝[<] T,
      Power.shellFactor (3/4) (1/2) (Power.amplitude (3/4) ν) / (2 * Real.log ((2:ℝ)^((3:ℝ)/4))) * Real.log (1/(T-t)) ≤
        ∑' j, (Power.block (3/4) j (coeff (θ t)))^(((1:ℝ)/2)/2) :=
  Power.besov_rate (hf.toSpectral ha (by norm_num) (by norm_num)) (by norm_num) (by norm_num) hn (q:=(1:ℝ)/2) (by norm_num)

example {ν T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath}
    (hf : ClassicalFiniteMaximal (1/4) ν φ θ T)
    (ha : SmoothDatum φ) (hn : 0 < ν) {b : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ b j) (hm : Antitone b) (hd : ¬ Summable b) :
    Tendsto (fun p : ℝ × ℕ => Power.shellSum (1/4) (1/3) b p.2 (coeff (θ p.1)))
      ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop :=
  Power.besov_independent (hf.toSpectral ha (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) hn (q:=(1:ℝ)/3) (by norm_num) h0 hm hd

#print axioms Power.lower_linear
#print axioms Power.lower_truncated
#print axioms Power.truncated_divergence
#print axioms Power.obstruction_monotone
#print axioms Power.obstruction_log
#print axioms Power.growth_rates
#print axioms Power.lower_besov
#print axioms Power.shell_summable
#print axioms Power.frequent_shell
#print axioms Power.obstruction_besov
#print axioms Power.terminal_besov
#print axioms Power.besov_independent
#print axioms Power.besov_rate

example {ν T : ℝ} {φ : Point → ℝ} {θ : PhysicalPath}
    (hf : ClassicalFiniteMaximal (3/4) ν φ θ T)
    (ha : SmoothDatum φ) (hn : 0 < ν) :
    ∃ m : ℕ, ∀ᶠ t in 𝓝[<] T, ∃ n : ℕ,
      Real.log (1/(T-t)) ≤ (n:ℝ) * (2 * Real.log ((2:ℝ)^((3:ℝ)/4))) ∧
      ∀ J : ℕ, (min n (J/5 - m) : ℕ) ≤
        Power.coverSum (3/4) (Power.amplitude (3/4) ν) (fun _ => 1) J (coeff (θ t)) :=
  Power.cover_rate (hf.toSpectral ha (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) hn

#print axioms Power.lower_cover
#print axioms Power.cover_window
#print axioms Power.cover_independent
#print axioms Power.cover_rate

end Besov

#print axioms PeriodicSQG.shells

/-- One constant works for every positive viscosity at β = 3/4.
The enclosed coefficient sum is required to converge at the trace. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ φ, admissible φ →
      ∀ T θ, firstFailure (3/4) ν φ θ T →
      ∃ b : K → ℂ, Summable (fun k => ‖b k‖^2) ∧
        (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
        ∀ᶠ J : ℕ in atTop, ∃ e : ℝ,
          HasSum (fun k => logarithmicWeight (2^J) k * ‖b k‖^2) e ∧
          c * (ν * ((2:ℝ)^J)^((3:ℝ)/4))^2 ≤ e := by
  obtain ⟨c,hc,h⟩ := PeriodicSQG.logarithmic (3/4) (by norm_num) (by norm_num)
  exact ⟨c,hc,fun ν hn φ ha T θ ht => (h ν hn φ ha T θ ht).2⟩

#print axioms DSQG.Ladder.Frame.diff_deriv
#print axioms DSQG.Ladder.Frame.transport
#print axioms DSQG.Ladder.Frame.no_window
#print axioms DSQG.Ladder.Frame.not_quiet
#print axioms DSQG.Ladder.logarithmic
#print axioms DSQG.Ladder.log_series
#print axioms DSQG.Ladder.peak.series
#print axioms PeriodicSQG.logarithmic

/-- A common weak trace and a common cutoff threshold for all real q > 3. -/
example {ν T : ℝ} {φ : X → ℝ} {θ : Path}
    (hn : 0 < ν) (ha : admissible φ) (hf : firstFailure (3/4) ν φ θ T) :
    ∃ (d : ℝ → ℝ) (b : K → ℂ), (∀ q, 3 < q → 0 < d q) ∧
      Summable (fun k => ‖b k‖^2) ∧
      (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
      ∀ᶠ J : ℕ in atTop, ∀ q : ℝ, 3 < q → ∃ e : ℝ,
        HasSum (fun k => (if k = 0 then 0 else
          (16 + 2 * (Real.log (2^J) - Real.log (min (r k) (2^J))))^q *
          min (r k) ((2:ℝ)^J) ^ 5 / r k) * ‖b k‖^2) e ∧
        d q * (ν * ((2:ℝ)^J)^((3:ℝ)/4))^2 ≤ e := by
  obtain ⟨_,d,_,hd,h⟩ := adaptive (3/4) (by norm_num) (by norm_num)
  obtain ⟨_,b,hs,ht,hJ⟩ := h ν hn φ ha T θ hf
  refine ⟨d,b,hd,hs,ht,?_⟩
  filter_upwards [hJ] with J hj
  exact hj.2.2

#print axioms DSQG.Adaptive.prepare
#print axioms DSQG.Adaptive.derivatives
#print axioms DSQG.Adaptive.stage
#print axioms DSQG.Adaptive.pay
#print axioms DSQG.Adaptive.advance
#print axioms DSQG.Adaptive.lower
#print axioms DSQG.Adaptive.at_time
#print axioms DSQG.Adaptive.at_trace
#print axioms DSQG.Adaptive.necessary
#print axioms DSQG.Adaptive.kernel_bound
#print axioms DSQG.Adaptive.pulse_series
#print axioms PeriodicSQG.adaptive
