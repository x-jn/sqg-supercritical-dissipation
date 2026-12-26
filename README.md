# Terminal spectra and large global solutions for supercritical dissipative SQG

**Jianuo Xu · Lean 4.37.1 · CC BY 4.0**

This project studies real, smooth, mean-zero initial data on
$\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ with normalized Haar measure. The equation is

$$
\partial_t\theta+u\cdot\nabla\theta+\nu\Lambda^\beta\theta=0,\qquad
u=J\nabla\Lambda^{-1}\theta,\quad J(a,b)=(-b,a),\quad
\Lambda=(-\Delta)^{1/2},\quad \nu>0,\quad 0<\beta<1.
$$

**Status.** We prove necessary conditions for a finite first singularity and a global theorem for a class of data with unbounded amplitude and critical Sobolev tails. We have no proof that a singularity occurs or that arbitrary smooth data remain regular at a fixed supercritical exponent.

## Results

Write $r=|k|$ and $a_k(t)=\widehat\theta(k,t)$. If the maximal smooth lifespan $T$ is finite, each coefficient has a limit $a_k(T)$ and the trace belongs to $L^2$. With $s=2-\beta$, for all sufficiently large dyadic $N$,

$$
\sum_{k\ne 0}\min(r,N)^{4-\beta}\min(1,N/r)|a_k(t)|^2
\ge c(\beta,\nu)N^\beta
\quad\text{when}\quad T/2\le t\le T,\quad \nu N^\beta(T-t)\le256.
$$

The same bound holds on the weak trace without assuming equality of its mass and the left limit. The squared critical Sobolev norm grows at least as $\log(1/(T-t))$. Dividing its Fourier weights by $1+\log(1+r)$ still leaves at least double logarithmic growth. The shell estimates include every finite positive Besov summation exponent and every nonnegative nonincreasing weight with divergent sum.

At $\nu N^\beta(T-t)\le 1$ the estimate in Theorem 1.2 gives, for every $\alpha>0$,

$$
\sum_{0<r\le N} r^4(1+\log_2(N/r))^{3+\alpha}|a_k|^2
    +N^5\sum_{r>N} r^{-1}|a_k|^2\ge c_{\beta,\alpha}\nu^2 N^{2\beta}.
$$

Lean proves the full range $\alpha>0$ with equivalent weights, explicit convergence and a common cutoff threshold. A single lacunary spectrum in Section 5.5 distinguishes this from the collection of fixed powers strictly below four.

For each fixed power and viscosity, the global criterion controls a critical norm on each high shell and the difference between mass and Hamiltonian. It allows any prescribed amplitude on the lowest shell. The examples can have arbitrarily large $\dot H^s$ energy beyond any prescribed cutoff, and produce a new Fourier mode at every sufficiently small positive time. The smallness assumptions in the criterion matter.

A separate analytic result on the torus provides conditions on the terminal trace for strong convergence in $L^2$. For instance $B^{1/6}_{2,\infty}$ suffices at $\beta=3/4$. Strong convergence alone does not establish smooth continuation.

At every fixed $0<\beta<1$, a second mechanism gives global solutions for the data $A F(x,Ly)$ with a fixed analytic shape of zero vertical average and $|A|\le\nu L^\beta/(2^{50}M)$, where $M$ is the explicit weighted sum bound in Corollary 9.3. The two waves $2A\cos(Ly)+2A\cos(x+2Ly)$ generate a new mode with amplitude greater than $A^2t/2$ at sufficiently small positive times. There is no bound on the two initial amplitudes independent of $L$. This is formalized for the physical equation.

Theorem 1.5 of the paper also permits a large vertical average, profiles with Fourier coefficients bounded by $M e^{-a(|j|+|m|)^\gamma}$, and small smooth perturbations of the full period. It gives $|A|\le c\nu L^{\beta+\gamma-1}$. For example, at $\beta=\gamma=3/4$ the amplitude can grow like $L^{1/2}$. This broader assertion has an analytic proof only.

On the plane a separate result excludes nonzero stationary backward profiles of the form $xyF(ye_1)$ for nonnegative radial $F$ in the specified harmonic extension class. An explicit nonzero example satisfies the extension assumptions. The profile theorem gives a strictly positive lower bound on its equation residual.

For the opposite slope, $-xyF(ye_1)$ with $F>0$, a separate argument uses the weighted Fisher information $\int_0^\infty r |F'(r)|^2/F(r)\,dr$. In the class specified in Section 12, it decays at least exponentially in similarity time. This excludes stationary profiles and ancient profiles with bounded information even just along a sequence of times going to the infinite past. A transverse additive offset is allowed. The main entries are [physical exclusion](Sqg/Fisher/Exclusion.lean), [ancient growth](Sqg/Fisher/Monotone.lean) and [an explicit admissible input](Sqg/Fisher.lean). Both orientations test affine geometries on the plane. The corresponding nonzero slopes give unbounded scalars and do not furnish data for the periodic problem.

For periodic data odd in the vertical coordinate, [the half-strip comparison](Sqg/Odd/Barrier.lean) preserves the sign on the northern half of a period. It also propagates signed sine barriers under an inequality for the normal component of the actual velocity. The statement includes the closed time endpoints.

## Signed rates and shear growth

Theorem 14.1 characterizes a finite first loss on a smooth trajectory. It uses the signed contribution of each closed triad to the order-three energy, divided between the two larger modes. At arbitrarily late times, simultaneously for every admissible cutoff and excess, some mode beats its own damping rate by more than that excess. The [physical proof](Sqg/Directed/Characterization.lean) works in both directions. The [explicit cutoff](Sqg/Directed/Moving.lean) grows as $(T-t)^{-1/2}$. In Theorem 14.2, selecting the cutoff inside a factor of two reaches the order $(T-t)^{-1}$ by an analytic estimate.

The [six-mode family](Sqg/DirectedExample/Persist.lean) uses the initial polynomial of [Kiselev and Nazarov, §2](https://arxiv.org/pdf/1106.4591v1), multiplied by a constant. For positive dissipation we obtain global solutions with arbitrarily high excess at a fixed mode for a positive time interval. Section 15 also proves analytically that for any fixed $0<\beta<1$ and $s>5/2$, the amplification factor of the full homogeneous $H^s$ norm and the accumulated positive excess can be arbitrarily large on short intervals of global solutions. The data may be chosen arbitrarily small in supremum norm by integer dilation. This does not produce a single trajectory losing smoothness.

For a shear on the unit shell, [Theorem 15.2](Sqg/Shear/Physical.lean) gives a quantitative global criterion and exponential decay of a weighted energy. Corollary 15.3 uses the perpendicular pairs from [Misiołek and Yoneda, equations (2.3)–(2.5)](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/69802/re996.pdf#page=4), retaining just one fast pair and changing the amplitudes. Proposition 15.4 shows why the two powers of the width in the unit-mode costs enter a uniform monotonicity criterion. It constructs global solutions with arbitrarily small initial weighted energy and strict initial increase.

## Verification

The statements in `Spec.lean` only import Mathlib. They use real functions of space and time, normalized Fourier integrals and the pointwise differential equation. The independent Comparator input is `Challenge.lean`. Its fifteen placeholders are excluded from the proof imports and default build. The proofs are in `Solution.lean` and the `Sqg/` library.

From the project directory with the pinned toolchain, Python 3.10 or later and a populated Mathlib cache, run

```sh
lake --no-build build +Mathlib:olean
python3 scripts/check.py
```

If using a fresh checkout with no dependency cache, run `lake exe cache get` first. The test script builds the default targets, checks that the challenge statements match the specification, runs eight application files with `lake env lean`, and verifies the printed axiom lists. On a Linux host with a supported sandbox, use

```sh
lake comparator
lake check --paranoid
```

The [theorem map](THEOREMS.md) gives the exact entry points and proof boundaries. See [verification](VERIFICATION.md) for the tests actually run and the macOS sandbox limitation.

## Paper and attribution

- Read the [spectral and large-data paper](output/pdf/sqg-supercritical-dissipation.pdf) or the [TeX source](paper/main.tex). The Hexagon submission identifier is [2612.08256](https://hexagonmath.org/2612.08256).
- With pdfLaTeX and the packages listed in the preamble, `python3 scripts/paper.py` builds the article, checks all citations and cross-references, and tests an independent rebuild from the generated [source zip](dist/sqg-supercritical-dissipation-tex.zip).
- The inviscid works by [Luis Silvestre](https://hexagonmath.org/2612.02082v1) and [Jianuo Xu](https://hexagonmath.org/2612.07945v1) informed the comparison with compression in the introduction. The exact source revisions appear in the bibliography. The dissipative proof does not import either development.
- OpenAI Codex and parallel AI agents contributed substantially to the research, argument development, Lean code, article and local checks. No independent human proof review is claimed. Mathematical statements outside the formalization require separate review.
- The [CC BY 4.0 license](LICENSE) covers the original mathematics, writing and proof code. Lean, Mathlib and other third-party works retain their own licenses.
