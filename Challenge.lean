/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Independent statements on the square torus

Only Mathlib is imported. The path is a real function in physical space.
We specify the two spatial multipliers through normalized integrals. No
spectral evolution law, existence principle, or continuation criterion
is assumed. The cutoff moments use squared Fourier moduli.
-/
@[expose] public section
noncomputable section
namespace PeriodicSQG
open Set Filter Topology
open scoped ContDiff

/-- Spatial coordinates on the periodic lift. -/
abbrev X := ℝ × ℝ
/-- Integer Fourier wavevectors. -/
abbrev K := ℤ × ℤ
/-- A real scalar indexed by physical time and position. -/
abbrev Path := ℝ → X → ℝ
/-- Side length of the square period cell. -/
abbrev length : ℝ := 2 * Real.pi

/-- Invariance under translation by every period vector. -/
def periodic (f : X → ℝ) : Prop :=
  ∀ x : X, ∀ k : K, f (x + (length * k.1, length * k.2)) = f x

/-- Integral over the square with probability area measure. -/
def average (f : X → ℝ) : ℝ :=
  (length ^ 2)⁻¹ * ∫ x in (0 : ℝ)..length, ∫ y in (0 : ℝ)..length, f (x,y)

/-- A real smooth periodic datum of average zero. -/
def admissible (φ : X → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ periodic φ ∧ average φ = 0

/-- Euclidean length of a wavevector. -/
def r (k : K) := Real.sqrt ((k.1 : ℝ)^2 + (k.2 : ℝ)^2)

/-- The positive-phase Fourier exponential. -/
def character (k : K) (x : X) :=
  Complex.exp (Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

/-- Negative-phase coefficient with normalized area measure. -/
def fourier (f : X → ℝ) (k : K) : ℂ :=
  ((length : ℂ)^2)⁻¹ * ∫ x in (0 : ℝ)..length, ∫ y in (0 : ℝ)..length,
    character (-k) (x,y) * (f (x,y) : ℂ)

/-- Real part of synthesis, used on rapidly decreasing coefficients. -/
def series (b : K → ℂ) (x : X) : ℝ := (∑' k, b k * character k x).re

/-- Counterclockwise rotation of the gradient of the inverse half-Laplacian. The constant mode is killed. -/
def velocity (a : K → ℂ) (x : X) : X :=
  (series (fun k => -(Complex.I * (k.2 : ℂ) * (a k / (r k : ℂ)))) x,
   series (fun k => Complex.I * (k.1 : ℂ) * (a k / (r k : ℂ))) x)

/-- Physical unforced drift and dissipation, with dissipation order β. -/
def rhs (β ν : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  -(fderiv ℝ f x (velocity (fourier f) x)) -
    ν * series (fun k => ((r k ^ β : ℝ) : ℂ) * fourier f k) x

/-- Joint smoothness and the pointwise equation on a closed time interval, with one-sided derivatives at the endpoints. -/
def solves (β ν : ℝ) (φ : X → ℝ) (θ : Path) (S : ℝ) : Prop :=
  0 < S ∧ θ 0 = φ ∧ average φ = 0 ∧
  ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ univ) ∧
  (∀ t ∈ Icc 0 S, periodic (θ t)) ∧
  ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => θ s x)
    (rhs β ν (θ t) x) (Icc 0 S) t

/-- Existence and uniqueness through every positive time. -/
def globalSolution (β ν : ℝ) (φ : X → ℝ) (θ : Path) : Prop :=
  ∀ S, 0 < S → solves β ν φ θ S ∧
    ∀ ψ, solves β ν φ ψ S → EqOn ψ θ (Icc 0 S)

/-- Unique solution on all shorter intervals and no smooth solution through the finite endpoint. -/
def firstFailure (β ν : ℝ) (φ : X → ℝ) (θ : Path) (T : ℝ) : Prop :=
  0 < T ∧ (∀ S, 0 < S → S < T → solves β ν φ θ S) ∧
    ∀ S ψ, solves β ν φ ψ S → S < T ∧ EqOn ψ θ (Icc 0 S)

/-- The cubic low-frequency energy, continued above the cutoff by the Hamiltonian weight. -/
def moment (N : ℝ) (a : K → ℂ) :=
  N * ∑' k, (min (r k) N ^ 3 / max (r k) N) * ‖a k‖^2

/-- A critical squared Sobolev weight divided by a logarithm. -/
def slowWeight (β : ℝ) (k : K) :=
  r k ^ (4-2*β) / (1 + Real.log (1 + r k))

/-- Uniform bounds at late times and on the weak terminal trace, including failure of summability. -/
def Obstruction (β ν c T : ℝ) (θ : Path) : Prop :=
  (∃ i : ℕ, ∀ j ≥ i, ∀ t ∈ Ico (T/2) T, ν * ((2:ℝ)^j)^β * (T-t) ≤ 256 →
    c * ((2:ℝ)^j)^(2*β-1) ≤ moment (2^j) (fourier (θ t))) ∧
  (∀ᶠ t in 𝓝[<] T, c / (64 * Real.log 2) * Real.log (1/(T-t)) ≤
    ∑' k, r k ^ (4-2*β) * ‖fourier (θ t) k‖^2) ∧
  (∀ᶠ t in 𝓝[<] T, c / 37 * Real.log (Real.log (1/(T-t))) ≤
    ∑' k, slowWeight β k * ‖fourier (θ t) k‖^2) ∧
  ∃ b : K → ℂ, Summable (fun k => ‖b k‖^2) ∧
    (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
    (∀ᶠ j : ℕ in atTop, c * ((2:ℝ)^j)^(2*β-1) ≤ moment (2^j) b) ∧
    ¬ Summable (fun k => slowWeight β k * ‖b k‖^2)

/-- The same positive constant works for every datum and exponent in range. -/
def Alternative : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧
    ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → ∀ φ, admissible φ →
      ((∃ θ, globalSolution β ν φ θ) ∨ ∃ T θ, firstFailure β ν φ θ T) ∧
      ∀ T θ, firstFailure β ν φ θ T → Obstruction β ν c T θ

/-- Squared norm in normalized L². -/
def mass (a : K → ℂ) := ∑' k, (1:ℝ) * ‖a k‖^2

/-- Mass minus the SQG Hamiltonian with matching normalization. -/
def excess (a : K → ℂ) := mass a - ∑' k, (r k)⁻¹ * ‖a k‖^2

/-- Explicit initial inequalities on mass, excess and every dyadic capped moment. -/
def neighborhood (β ν B L : ℝ) (a : K → ℂ) : Prop :=
  0 < B ∧ 1 ≤ L ∧ 65536 * (120 / ((2:ℝ)^β - 1) * B) ≤ ν ∧
  65536 * (10 * Real.sqrt (mass a)) ≤ ν * L^β ∧
  8 * L^4 * excess a ≤ (B * L^β)^2 ∧
  ∀ j : ℕ, let N := (2:ℝ)^j
           (∑' k, ((max 1 (min (r k) N))^5 - 1)^2 * ‖a k‖^2) < (B * N^3 * N^β)^2

/-- The spectral neighborhood gives a unique global smooth solution. -/
def Stability : Prop :=
  ∀ β ν : ℝ, 0 < β → β ≤ 1 → 0 < ν → ∀ φ, admissible φ →
    ∀ B L, neighborhood β ν B L (fourier φ) → ∃ θ, globalSolution β ν φ θ

/-- The mode and the neighborhood parameters are fixed before the cutoff
and the prescribed high-frequency norm are chosen. -/
def LargeData : Prop :=
  ∀ β ν : ℝ, 0 < β → β ≤ 1 → 0 < ν →
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ (m L : ℝ) (n : ℤ), M < m ∧ 1 ≤ L ∧ 2 ≤ n ∧
      ∀ R H : ℝ, 1 ≤ R → 0 < H → ∃ φ : X → ℝ, admissible φ ∧
        neighborhood β ν B L (fourier φ) ∧ fourier φ (1,0) = m ∧ M^2 < mass (fourier φ) ∧
        2*m < φ 0 ∧ H^2 < ∑' k, (if R < r k then (r k ^ (2-β))^2 else 0) * ‖fourier φ k‖^2 ∧
        fourier φ (1,n) = 0 ∧ ∃ θ, globalSolution β ν φ θ ∧
          (∀ᶠ t in 𝓝[>] (0:ℝ), fourier (θ t) (1,n) ≠ 0)

/-- The dyadic shell index. The zero mode is assigned index zero. -/
def shell (k : K) : ℕ :=
  Nat.find (show ∃ j : ℕ, r k < (2:ℝ)^j from
    pow_unbounded_of_one_lt (r k) (by norm_num : (1:ℝ) < 2)) - 1

/-- The order adapted to an arbitrary positive dissipation exponent. -/
def adaptedMoment (β N : ℝ) (a : K → ℂ) :=
  N * ∑' k, (min (r k) N ^ (4-β) / max (r k) N) * ‖a k‖^2

/-- The finite part of the critical Fourier energy with prescribed shell weights. -/
def observed (β : ℝ) (g : ℕ → ℝ) (m : ℕ) (a : K → ℂ) :=
  ∑' k, (if r k < (2:ℝ)^m then g (shell k) else 0) * r k ^ (4-2*β) * ‖a k‖^2

/-- Necessary conditions at every positive exponent. The time and cutoff
thresholds in the last limit can be chosen independently. -/
def AllPowers : Prop :=
  ∀ β ν : ℝ, 0 < β → β ≤ 1 → 0 < ν →
    ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧
      ∀ φ, admissible φ → ∀ T θ, firstFailure β ν φ θ T →
      (∃ i : ℕ, ∀ j ≥ i, ∀ t ∈ Ico (T/2) T, ν * ((2:ℝ)^j)^β * (T-t) ≤ 256 →
        c * ((2:ℝ)^j)^β ≤ adaptedMoment β (2^j) (fourier (θ t))) ∧
      (∀ᶠ t in 𝓝[<] T,
        C * Real.log (1/(T-t)) ≤ ∑' k, r k ^ (4-2*β) * ‖fourier (θ t) k‖^2 ∧
        D * Real.log (Real.log (1/(T-t))) ≤ ∑' k, slowWeight β k * ‖fourier (θ t) k‖^2) ∧
      (∃ b : K → ℂ, Summable (fun k => ‖b k‖^2) ∧
        (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
        (∀ᶠ j : ℕ in atTop, c * ((2:ℝ)^j)^β ≤ adaptedMoment β (2^j) b) ∧
        (¬ Summable (fun k => slowWeight β k * ‖b k‖^2)) ∧
        ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) → Antitone g → ¬ Summable g →
          ¬ Summable (fun k => g (shell k) * r k ^ (4-2*β) * ‖b k‖^2)) ∧
      ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) → Antitone g → ¬ Summable g →
        Tendsto (fun p : ℝ × ℕ => observed β g p.2 (fourier (θ p.1)))
          ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop

/-- Critical energy on one half-open dyadic shell. -/
def criticalBlock (β : ℝ) (j : ℕ) (a : K → ℂ) :=
  ∑' k, (if shell k = j then r k ^ (4-2*β) else 0) * ‖a k‖^2

/-- One common terminal trace, all finite positive summation exponents,
and divergence with no relation imposed between time and cutoff. -/
def Shells : Prop :=
  ∀ β ν : ℝ, 0 < β → β ≤ 1 → 0 < ν →
    ∃ (A : ℝ) (c : ℝ → ℝ), 0 < A ∧ (∀ q, 0 < q → 0 < c q) ∧
      ∀ φ, admissible φ → ∀ T θ, firstFailure β ν φ θ T →
      (∃ b : K → ℂ, Summable (fun k => ‖b k‖^2) ∧
        (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
        (∃ᶠ i : ℕ in atTop, A ≤ criticalBlock β i b) ∧
        ∀ q : ℝ, 0 < q → ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) → Antitone g → ¬ Summable g →
          ¬ Summable (fun i => g i * (criticalBlock β i b)^(q/2))) ∧
      ∀ q : ℝ, 0 < q →
      (∀ᶠ t in 𝓝[<] T, c q * Real.log (1/(T-t)) ≤
        ∑' i, (criticalBlock β i (fourier (θ t)))^(q/2)) ∧
      ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) → Antitone g → ¬ Summable g →
        Tendsto (fun p : ℝ × ℕ =>
          ∑ i ∈ Finset.range p.2, g i * (criticalBlock β i (fourier (θ p.1)))^(q/2))
          ((𝓝[<] T) ×ˢ (atTop : Filter ℕ)) atTop

/-- The zero mode is omitted. Below N the weight is r⁴(16+2 log(N/r))¹⁰.
Above N it is 16¹⁰ N⁵/r. -/
def logarithmicWeight (N : ℝ) (k : K) :=
  if k = 0 then 0 else
    (16 + 2 * (Real.log N - Real.log (min (r k) N)))^10 * min (r k) N ^ 5 / r k

/-- A lower bound on an actual convergent sum, expressed using HasSum. -/
def logarithmicBound (β ν c : ℝ) (J : ℕ) (a : K → ℂ) : Prop :=
  ∃ e : ℝ, HasSum (fun k => logarithmicWeight (2^J) k * ‖a k‖^2) e ∧
    c * (ν * ((2:ℝ)^J)^β)^2 ≤ e

/-- Uniform over positive viscosities and all admissible data. -/
def Logarithmic : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ∀ φ, admissible φ → ∀ T θ, firstFailure β ν φ θ T →
      (∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T,
        ν * ((2:ℝ)^J)^β * (T-t) ≤ 1 → logarithmicBound β ν c J (fourier (θ t))) ∧
      ∃ b : K → ℂ, Summable (fun k => ‖b k‖^2) ∧
        (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
        ∀ᶠ J : ℕ in atTop, logarithmicBound β ν c J b

/-- The truncated moments have summable Fourier series. -/
def truncation (M : ℝ) (a : K → ℂ) (k : K) :=
  min (r k) M ^ 5 / max (r k) M * ‖a k‖^2

/-- The observation ladder and the weighted series use the same coefficients. -/
def adaptiveBound (β ν c : ℝ) (d : ℝ → ℝ) (J : ℕ) (a : K → ℂ) : Prop :=
  (∀ i ≤ J, Summable (truncation (2^(J-i)) a)) ∧
  c * (ν * ((2:ℝ)^J)^β) ≤
    ∑ i ∈ Finset.Icc 0 J, ((i:ℝ) + 16) * Real.sqrt (∑' k, truncation (2^(J-i)) a k) ∧
  ∀ q : ℝ, 3 < q → ∃ e : ℝ,
    HasSum (fun k => (if k = 0 then 0 else
      (16 + 2 * (Real.log (2^J) - Real.log (min (r k) (2^J))))^q *
        min (r k) ((2:ℝ)^J) ^ 5 / r k) * ‖a k‖^2) e ∧
    d q * (ν * ((2:ℝ)^J)^β)^2 ≤ e

/-- A single trace and a common threshold in J for every real q > 3. -/
def AdaptiveObstruction : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ (c : ℝ) (d : ℝ → ℝ), 0 < c ∧ (∀ q, 3 < q → 0 < d q) ∧
    ∀ ν : ℝ, 0 < ν → ∀ φ, admissible φ → ∀ T θ, firstFailure β ν φ θ T →
      (∀ᶠ J : ℕ in atTop, ∀ t ∈ Ico (T/2) T,
        ν * ((2:ℝ)^J)^β * (T-t) ≤ 1 → adaptiveBound β ν c d J (fourier (θ t))) ∧
      ∃ b : K → ℂ, Summable (fun k => ‖b k‖^2) ∧
        (∀ k, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 (b k))) ∧
        ∀ᶠ J : ℕ in atTop, adaptiveBound β ν c d J b

/-- The original analytic label length, before compressing the vertical coordinate. -/
def labelLength (k : K) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

/-- A finite sum formulation, so no default value for a divergent series is used. -/
def shapeBudget (F : X → ℝ) (M : ℝ) : Prop :=
  1 ≤ M ∧ (∀ k : K, k.2 = 0 → fourier F k = 0) ∧
  ∀ s : Finset K, (∑ k ∈ s, (labelLength k + 1) * labelLength k ^ 5 *
    Real.exp (labelLength k) * ‖fourier F k‖) ≤ M

/-- Vertical compression of any fixed profile with the indicated analytic bound. -/
def Oscillatory : Prop :=
  ∀ (β ν : ℝ), 0 < β → β ≤ 1 → 0 < ν →
  ∀ (F : X → ℝ) (M : ℝ), admissible F → shapeBudget F M →
  ∀ (L : ℕ), 2 ≤ L → ∀ A : ℝ, |A| ≤ ν * (L : ℝ) ^ β / (2^50 * M) →
    let φ := fun x : X => A * F (x.1, (L : ℝ)*x.2)
    admissible φ ∧ ∃ θ, globalSolution β ν φ θ

/-- The input waves lie on different circles and have different directions. -/
def twoFast (A : ℝ) (L : ℕ) (x : X) : ℝ :=
  A * (2 * Real.cos ((L : ℝ) * x.2) + 2 * Real.cos (x.1 + 2 * ((L : ℝ) * x.2)))

/-- A constant independent of the exponent, viscosity and period, including a lower
bound on the growth of a physical mode absent at the initial time. -/
def FastTransfer : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ β ν : ℝ, 0 < β → β ≤ 1 → 0 < ν →
    ∀ L : ℕ, 2 ≤ L → ∀ A : ℝ, 0 < |A| → |A| ≤ c * (ν * (L : ℝ)^β) →
      admissible (twoFast A L) ∧
      fourier (twoFast A L) (0,(L : ℤ)) = (A : ℂ) ∧
      fourier (twoFast A L) (1,(L : ℤ)*2) = (A : ℂ) ∧
      fourier (twoFast A L) (1,(L : ℤ)*3) = 0 ∧
      ∃ θ, globalSolution β ν (twoFast A L) θ ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), A^2/2 * t < ‖fourier (θ t) (1,(L : ℤ)*3)‖


/-- The odd scalar is compared on one half period with an arbitrary signed
multiple of the first sine mode. Every assumption is on physical data or
on the velocity and a one-dimensional test function. -/
def OddComparison : Prop :=
  ∀ β ν S : ℝ, 0 < β → β ≤ 1 → 0 < ν →
  ∀ (φ : X → ℝ) (θ : Path), solves β ν φ θ S →
    (∀ x : X, φ (x.1,-x.2) = -φ x) →
    (∀ t ∈ Icc 0 S, ∀ x : X, θ t (x.1,-x.2) = -θ t x) ∧
    ∀ (σ : ℝ) (B B' : ℝ → ℝ),
      (∀ t ∈ Icc 0 S, HasDerivWithinAt B (B' t) (Icc 0 S) t) →
      (∀ x : X, x.2 ∈ Icc (0 : ℝ) Real.pi → σ * φ x ≤ B 0 * Real.sin x.2) →
      (∀ t ∈ Icc 0 S, ∀ x : X, x.2 ∈ Ioo (0 : ℝ) Real.pi →
        -(velocity (fourier (θ t)) x).2 * B t * Real.cos x.2 ≤
          (B' t + ν * B t) * Real.sin x.2) →
      ∀ t ∈ Icc 0 S, ∀ x : X, x.2 ∈ Icc (0 : ℝ) Real.pi →
        σ * θ t x ≤ B t * Real.sin x.2


/-- A signed rate for each ordered pair. Only the uniquely shortest member
may be the first input. If both recipient coefficients vanish, the numerator
and the rate are both zero. -/
def netRate (a : K → ℂ) (p q : K) : ℝ :=
  let l := -(p+q)
  let x := r p
  let y := r q
  let z := r l
  let d := (p.1 : ℝ) * (q.2 : ℝ) - (p.2 : ℝ) * (q.1 : ℝ)
  let w := fun t : ℝ => (1+t)^6
  let num := if 0 < x ∧ x < y ∧ x < z then
      (w z * (x⁻¹ - y⁻¹) + w x * (y⁻¹ - z⁻¹) + w y * (z⁻¹ - x⁻¹)) *
        (d * (a p * a q * a l).re)
    else 0
  num / (((1+y)^3)^2 * ‖a q‖^2 + ((1+z)^3)^2 * ‖a l‖^2)

/-- A single time works simultaneously for every admissible cutoff and excess. -/
def netBursts (β ν T M : ℝ) (θ : Path) : Prop :=
  ∀ s c B : ℝ, s < T → c < 1 →
    ∃ t ∈ Ioo (max 0 s) T, ∀ N L : ℝ, 0 ≤ L →
      24 * max N 0 * ((2 * max N 0 + 1) * Real.sqrt M) + L ≤ B + c / (T-t) →
        ∃ q : K, N < r q ∧
          Summable (fun p => if N < r p then netRate (fourier (θ t)) p q else 0) ∧
          ν * r q ^ β + L < ∑' p, if N < r p then netRate (fourier (θ t)) p q else 0

/-- A two-sided test on physical trajectories, including the time of first failure. -/
def DirectedTransfer : Prop :=
  ∀ β ν T : ℝ, 0 < β → β ≤ 1 → 0 < ν →
    ∀ φ θ, admissible φ →
      Summable (fun k => (1:ℝ) * ‖fourier φ k‖^2) ∧
      (firstFailure β ν φ θ T ↔ 0 < T ∧
        (∀ S, 0 < S → S < T → solves β ν φ θ S) ∧
        netBursts β ν T (mass (fourier φ)) θ)

/-- For arbitrary prescribed excess, a global solution beats the damping rate
by more than that amount on an initial interval of positive times at the fixed
mode (0,2). The length of the interval may depend on the data. -/
def TransientTransfer : Prop :=
  ∀ β ν : ℝ, 0 < β → β ≤ 1 → 0 < ν → ∀ L : ℝ, ∃ φ θ,
    admissible φ ∧ globalSolution β ν φ θ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Summable (fun p => if 0 < r p then netRate (fourier (θ t)) p (0,2) else 0) ∧
      ν * r (0,2) ^ β + L <
        ∑' p, if 0 < r p then netRate (fourier (θ t)) p (0,2) else 0

/-- A sixth-power weight with a flat region in the horizontal frequency. -/
def shearWeight (h : ℝ) (k : K) : ℝ :=
  (if 1 < r k then 1 - (r k)⁻¹ else 0) *
    max 1 (max (h * |(k.1 : ℝ)|) |(k.2 : ℝ)|) ^ 6

def shearEnergy (h : ℝ) (a : K → ℂ) : ℝ :=
  ∑' k, shearWeight h k * ‖a k‖^2

def shearBudget (β ν h A Y : ℝ) (a : K → ℂ) : Prop :=
  0 < h ∧ h ≤ 1/4 ∧ 0 ≤ A ∧ 0 ≤ Y ∧ mass a ≤ A^2 ∧
    (2:ℝ)^24 * (A*h*h^β + Y*(h^β/h) + (h^β/h)*Real.sqrt (shearEnergy h a)/Real.sqrt h) ≤ ν

/-- In the first case, symmetry removes the other unit mode for all time.
In the second, the data may have full support. -/
def shearData (β ν h A : ℝ) (a : K → ℂ) : Prop :=
  ((∀ k : K, ¬(2:ℤ) ∣ k.2 → a k = 0) ∧ shearBudget β ν h A 0 a) ∨
  (∃ Y : ℝ, (∀ k : K, r k = 1 → k.2 ≠ 0 → ‖a k‖ ≤ Y) ∧
    shearBudget β ν h A (Y + Real.sqrt (mass a) * Real.sqrt (excess a)/ν) a)

def ShearStability : Prop :=
  ∀ β ν h A : ℝ, 0 < β → β ≤ 1 → 0 < ν → 0 < h → h ≤ 1/4 → ∀ φ : X → ℝ, admissible φ →
    Summable (fun k => (1:ℝ) * ‖fourier φ k‖^2) ∧
    Summable (fun k => shearWeight h k * ‖fourier φ k‖^2) ∧
    (shearData β ν h A (fourier φ) → ∃ θ, globalSolution β ν φ θ ∧
      ∀ t, 0 ≤ t → Summable (fun k => shearWeight h k * ‖fourier (θ t) k‖^2) ∧
        Real.exp (ν*t) * shearEnergy h (fourier (θ t)) ≤ shearEnergy h (fourier φ))

/-- A family of large smooth solutions on a fixed initial support.
The inequality at the mixed frequency holds for all sufficiently small positive times. -/
def ShearWaves : Prop :=
  ∀ β ν h : ℝ, 0 < β → β ≤ 1 → 0 < ν → 0 < h → h ≤ 1/4 →
    let m := ν / (2^30 * h * h^β)
    let d := m * h^2 * Real.sqrt h
    let φ := fun x : X => 2*m*Real.cos x.1 + 2*d*Real.cos (2*x.2)
    0 < m ∧ 0 < d ∧ admissible φ ∧ fourier φ (1,0) = (m : ℂ) ∧
    fourier φ (1,2) = 0 ∧ ∃ θ, globalSolution β ν φ θ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (m*d/2) * t < ‖fourier (θ t) (1,2)‖

/-- At the reciprocal integer widths, a sufficiently strong unit mode can
produce strict increase of arbitrarily small initial shear energy in a
global smooth solution. Both axial directions are included. -/
def ShearRise : Prop :=
  ∀ β ν h m ε : ℝ, 0 < β → β ≤ 1 → 0 < ν → 0 < h → h ≤ 1/4 →
    0 < m → 0 < ε → ∀ n : ℕ, h * (n:ℝ) = 1 → ∀ p : K, p = (1,0) ∨ p = (0,1) →
    2^20 * ν < m * (3*h*h^β + (if p.2 = 0 then 0 else 1)*(h^β/h)) →
    ∃ φ θ, admissible φ ∧ globalSolution β ν φ θ ∧
      ‖fourier φ p‖ = m ∧ mass (fourier φ) ≤ 6*m^2 ∧
      (∀ k : K, r k = 1 → k.2 ≠ 0 → ‖fourier φ k‖ ≤ if p.2 = 0 then 0 else m) ∧
      shearEnergy h (fourier φ) ≤ 384*(m*ε)^2 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), shearEnergy h (fourier φ) < shearEnergy h (fourier (θ t))

/-! These placeholders are isolated Comparator inputs. -/
theorem alternative : Alternative := by sorry
theorem stability : Stability := by sorry
theorem largeData : LargeData := by sorry
theorem allPowers : AllPowers := by sorry
theorem shells : Shells := by sorry
theorem logarithmic : Logarithmic := by sorry
theorem adaptive : AdaptiveObstruction := by sorry
theorem oscillatory : Oscillatory := by sorry
theorem fastTransfer : FastTransfer := by sorry
theorem oddComparison : OddComparison := by sorry
theorem directedTransfer : DirectedTransfer := by sorry
theorem transientTransfer : TransientTransfer := by sorry
theorem shearStability : ShearStability := by sorry
theorem shearWaves : ShearWaves := by sorry
theorem shearRise : ShearRise := by sorry

end PeriodicSQG
