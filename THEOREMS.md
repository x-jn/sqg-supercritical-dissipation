# Theorem map

The fifteen statements below use the namespace `PeriodicSQG` in [Spec.lean](Spec.lean). Their proofs are in [Solution.lean](Solution.lean). The comparison input [Challenge.lean](Challenge.lean) repeats the specification with the proof bodies removed. It is excluded from the default targets and all proof imports.

| Result in the article | Declaration | Exact scope |
| --- | --- | --- |
| Theorem 1.1, cubic observation and Proposition 6.1 | `alternative : Alternative` | For every positive viscosity, one positive constant works over the full interval from 3/4 to 1. The alternative includes existence, uniqueness and nonextendibility in the finite branch. |
| Theorem 1.1 with observation power 4 − β | `allPowers : AllPowers` | All 0 < β ≤ 1. The physical time interval ends at the first singular time. The endpoint estimate is on the limiting coefficients. |
| Theorem 1.2 with exponent ten | `logarithmic : Logarithmic` | The sum converges in the sense of `HasSum` on the orbit and on its limiting coefficients. Equivalent weights use $16+2\log(N/r)$ below $N$ and $16$ above $N$, both to the tenth power. |
| Theorem 1.2, both estimates | `adaptive : AdaptiveObstruction` | One positive coefficient works for the sum with linear weights 16 + i. A single cutoff threshold and trace work for all real logarithmic powers q > 3. Each lower bound has its own positive constant depending only on β and q. |
| Corollary 1.3, every real q > 0 | `shells : Shells` | One trace works for all q and weights. This includes a uniform positive threshold attained infinitely often and a lower bound on the rate for each q. |
| Theorem 8.1 | `stability : Stability` | Nonzero viscosity and the explicit initial inequalities in `neighborhood`. The public conclusion is global existence and uniqueness. |
| Theorem 1.4 | `largeData : LargeData` | Choose β and ν first. The large lowest coefficient, a new mode and neighborhood parameters are fixed before the cutoff and desired high-frequency norm. |
| Corollary 9.3, fixed shape | `oscillatory : Oscillatory` | Smooth physical profiles with zero vertical average and an explicit analytic budget. The amplitude bound is uniform for all integer compressions L ≥ 2. |
| Corollary 9.3, two waves | `fastTransfer : FastTransfer` | A single positive constant works for 0 < β ≤ 1 and ν > 0. Global existence, two large initial coefficients and strict growth of a previously absent third mode on a data-dependent time interval. |
| Proposition 13.1 | `oddComparison : OddComparison` | Oddness and signed sine barriers on the upper half of a vertical period, with the normal velocity of the given physical solution. |
| Theorem 14.1 | `directedTransfer : DirectedTransfer` | Exact signed test for first failure, with simultaneous cutoffs, explicit budget and summability in the physical formulation. |
| Proposition 14.3 | `transientTransfer : TransientTransfer` | Every prescribed rate excess is attained on a positive initial interval of some global solution at the fixed index (0,2). |
| Theorem 15.2 | `shearStability : ShearStability` | Explicit weighted estimate for all positive viscosities, including both the symmetry and unrestricted-support cases. |
| Corollary 15.3 | `shearWaves : ShearWaves` | The stated two cosines yield the strict mixed-coefficient inequality on an open initial interval. |
| Proposition 15.4 | `shearRise : ShearRise` | Both axial choices and every reciprocal integer width in the statement. Tail energy rises strictly on a global smooth solution. |

The table refers to the spectral and large-data article. Some formal statements include the critical endpoint β = 1. For β < 1 the paper also treats other observation powers analytically. No result in the table asserts the occurrence of a singularity.

## Internal checkpoints

The following declarations are under `DSQG`. These theorems have proofs in Lean. The last two rows are equivalences of open propositions.

| Subject | Entry points | Files |
| --- | --- | --- |
| Fourier integrals, synthesis and equivalence | `fourierEquiv`, `SmoothDatum.closed_solves_iff`, `ClassicalFiniteMaximal.toSpectral`, `FiniteMaximal.toClassical` | [coefficients](Sqg/Fourier.lean), [bridge](Sqg/Fourier/Bridge.lean) |
| Local theory, continuation and blowup test | `local_theory`, `continuation`, `FiniteMaximal.blowup`, `ClassicalFiniteMaximal.rate` | [local](Sqg/Local.lean), [lifespan](Sqg/Lifespan.lean), [physical lifespan](Sqg/Fourier/Lifespan.lean) |
| Mass, maximum principle and Hamiltonian | `ClassicalSolves.energy_equality`, `Solves.max_principle`, `Solves.ham_deriv`, `Solves.excess_deriv` | [mass](Sqg/Fourier/Energy.lean), [transport](Sqg/Transport/Maximum.lean), [balances](Sqg/Balances.lean) |
| Positive viscosity and time rescaling | `finiteMaximal_scale_iff`, `ClassicalFiniteMaximal.scale`, `ClassicalGlobal.scale` | [coefficients](Sqg/Scaling.lean), [physical](Sqg/Fourier/Scaling.lean) |
| Three-frequency estimate and concentration | `Power.flux_bound16`, `Power.grad_bound`, `Power.concentration` | [flux](Sqg/Power/Flux.lean), [gradient](Sqg/Power/Gradient.lean), [concentration](Sqg/Power/Concentration.lean) |
| Smoothing and nested intervals | `Power.smooth_window`, `Power.pointwise`, `Power.terminal` | [smoothing](Sqg/Power/Window.lean), [pointwise](Sqg/Power/Pointwise.lean), [trace](Sqg/Power/Trace.lean) |
| Critical norms and independent limits | `Power.rates`, `Power.independent_cutoffs`, `Power.terminal_besov`, `Power.besov_independent`, `Power.besov_rate` | [trace](Sqg/Power/Trace.lean), [shells](Sqg/Power/SumFailure.lean), [rate](Sqg/Power/SumRates.lean) |
| Proposition 6.2, shell counts | `Power.cover_window`, `Power.cover_independent`, `Power.cover_rate` | [count](Sqg/Power/SumWindow.lean), [rate](Sqg/Power/SumRates.lean) |
| Independent observation power 4 − σ | `Cascade.Wide.pointwise`, `Cascade.Wide.at_trace`, `Cascade.Wide.Example.not_trace` | [0 < σ ≤ β](Sqg/Cascade/QuotientWideFloor.lean), [strictness](Sqg/Cascade/QuotientWideSeparation.lean) |
| Strong convergence tests | `Cascade.Defect.reciprocal_series`, `Cascade.Defect.strong_of_sobolev`, `Cascade.Defect.strong_half` | [spectral tests](Sqg/Cascade/QuotientStrong.lean) |
| Initial conditions and examples | `Endpoint.global_of_critical`, `Endpoint.critical_examples`, `large_critical_global` | [criterion](Sqg/Endpoint/Main.lean), [examples](Sqg/Endpoint/ExampleCritical.lean), [application](Sqg/Applications.lean) |
| Adaptive thresholds and real powers | `Adaptive.lower`, `Adaptive.necessary`, `Adaptive.pulse_series` | [descent](Sqg/Adaptive/Descent.lean), [trace](Sqg/Adaptive/Floor.lean), [summation](Sqg/Adaptive/Series.lean) |
| Proposition 9.1, nonlinear estimate | Anisotropic.lattice, Anisotropic.symbol_bound, Anisotropic.wiener, Anisotropic.galerkin_estimate | [symbol](Sqg/Anisotropic/Symbol.lean), [barrier](Sqg/Anisotropic/Wiener.lean), [evolution](Sqg/Anisotropic/Global.lean) |
| Proposition 9.1 and Corollary 9.3 | Anisotropic.global_of_prepared, Anisotropic.stretch_prepared, Anisotropic.StretchExample.growth | [bridge](Sqg/Anisotropic/Bridge.lean), [compression](Sqg/Anisotropic/Stretch.lean), [interaction](Sqg/Anisotropic/StretchExample.lean) |
| Theorem 11.1, normalized plane profiles | `Profile.Sheet.Extension.fractional_gain`, `Profile.Sheet.Extension.physical_threshold`, `Profile.Sheet.physical_sheet_exclusion` | [comparison](Sqg/Profile/SheetGain.lean), [strict inequality](Sqg/Profile/SheetDefect.lean), [exclusion](Sqg/Profile/Sheet.lean) |
| Section 12, stream response in a sector | `Fisher.Polar.stream`, `Fisher.signSymbol_pos`, `Fisher.pair_nonneg` | [mixed problem](Sqg/Fisher/Polar.lean), [symbol](Sqg/Fisher/Sign.lean), [pairing](Sqg/Fisher/Pair.lean) |
| Theorem 12.1, compression | `Fisher.Jet.bochner`, `Fisher.integrated_gain`, `Fisher.heat_nonneg`, `Fisher.physical_exclusion` | [identity](Sqg/Fisher/Bochner.lean), [integration](Sqg/Fisher/Convex.lean), [dissipation](Sqg/Fisher/Heat.lean), [plane](Sqg/Fisher/Exclusion.lean) |
| Theorem 12.1, ancient obstruction and nonzero example | `Fisher.energy_inequality`, `Fisher.scaled_antitone`, `Fisher.ancient_growth`, `Fisher.no_bounded_ancient`, `Fisher.Pole.admissible`, `Fisher.Pole.pole_defect` | [evolution](Sqg/Fisher/Evolution.lean), [growth](Sqg/Fisher/Monotone.lean), [example](Sqg/Fisher.lean) |
| Proposition 13.1, comparison on a half period | `North.anti_solves`, `North.diss_bound`, `North.barrier` | [symmetry](Sqg/Odd/Evolution.lean), [resolvent](Sqg/Odd/Resolvent.lean), [comparison](Sqg/Odd/Barrier.lean) |
| Signed transfer and the finite-row identity | `Directed.work_signed`, `Directed.row_finite`, `Directed.signed_abs` | [identity](Sqg/Directed/SignedSeries.lean), [row](Sqg/DirectedExample/Persist.lean), [kernel](Sqg/Directed/Signed.lean) |
| Excess beyond a growing cutoff and the primitive inequality | `Directed.moving_pulse`, `Directed.accumulated`, `Directed.physical_iff` | [disk](Sqg/Directed/Moving.lean), [primitive](Sqg/Directed/Net.lean), [physical equivalence](Sqg/Directed/Characterization.lean) |
| Exact six-mode example | `DirectedExample.small_global`, `DirectedExample.row_radical`, `DirectedExample.row_discontinuous`, `DirectedExample.large_global` | [initial data](Sqg/DirectedExample/Base.lean), [value](Sqg/DirectedExample/Value.lean), [persistence](Sqg/DirectedExample/Persist.lean) |
| Unit shear and transverse control | `Shear.transfer_bound`, `Shear.unit_mode_drift`, `Shear.waves_separation`, `Shear.Sharpness.global_rise` | [transfer](Sqg/Shear/Bound.lean), [drift](Sqg/Shear/Transverse.lean), [separation](Sqg/Shear/Example.lean), [increase](Sqg/Shear/Sharpness.lean) |
| Actual PDE versions of the targets | `goalA_iff_classical`, `goalB_iff_classical` | [bridge](Sqg/Fourier/Bridge.lean) |
| Fixed β = 3/4, reduction to finite rational tests | `problemA_iff_certifiedGrowth`, `problemB_iff_no_certificates` | [certificate criterion](Sqg/Compact/Certificate.lean) |

## Boundaries

- The improvement from a prescribed cutoff in Theorem 14.1 to the transport scale in Theorem 14.2 and the general-order estimate in Theorem 15.1 and the integrated growth in Theorem 15.5 and Corollary 15.6 are outside the Lean statements.

- Theorem 1.5 and Section 10 use a time-dependent shear, analytic estimates and perturbation stability. These extensions are only proved in the paper. Proposition 9.1 is proved in Lean with a strict bound on each finite sum. A strict bound on the infinite sum suffices.

- Equation (5.12) is formalized as `DSQG.Ladder.logarithmic` in [Floor](Sqg/Ladder/Floor.lean). The [weighted sum](Sqg/Ladder/Weight.lean) is deduced for the exponent ten. The proof of the stronger result in Lean uses finite sums of cutoff differences and an identity at each change of cutoff. The strict separation example in Section 5 is analytic.

- The analytic argument with arbitrary 2(2 − β) < γ < 4 includes the smaller γ cases by the monotonicity of the normalized weight. Lean proves the adapted, wide and cubic versions indicated above.
- The spectral results on the plane and the imposed affine compression calculation are analytic. The separate plane profile theorem requires the stated harmonic extensions. It does not assert that all similarity limits are affine, stationary or nonnegative in a quadrant.
- The strong trace tests in Section 7 use a different comparison from the spectral tests in the table. In particular, at β = 3/4 the analytic sufficient condition with Sobolev–Besov index 1/6 is weaker than the sufficient half-derivative condition in `strong_half`. The stronger analytic conclusion is outside the scope of that Lean result.
- The finite test criterion requires one fixed initial bound across all requested growth levels. Exhibiting finitely many levels does not prove the existence of a singular solution.
- For rapidly decreasing coefficients the relevant sums are proved convergent. At the trace, divergence uses `¬ Summable` or divergence of finite partial sums. No conclusion about divergence is drawn from the default value of a divergent infinite sum.
