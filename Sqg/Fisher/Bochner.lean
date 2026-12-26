/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Fisher.Jets

/-!
# Subharmonicity of the radial Fisher density

In the three-dimensional radial variable r = exp t the quantity
$\left(\partial_r V\right)^2/V$ is subharmonic. Multiplication by $r^2$
puts the radial term into divergence form in t. The identity below
is pointwise, with no integration or boundary hypotheses.
-/

@[expose] public section
noncomputable section
namespace DSQG.Fisher

open Filter Topology

private def first (a b u v : ℝ) := 2 * (b / a) * v - (b / a)^2 * u

private def second (a b u v m n : ℝ) :=
  first a b m n + 2 / a * (v - b / a * u)^2

private theorem firstRule {f g : RFun} {x : ℝ} (hp : 0 < f x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y => g y ^ 2 / f y)
      (first (f x) (g x) (deriv f x) (deriv g x)) x := by
  convert (hg.hasDerivAt.fun_pow 2).fun_div hf.hasDerivAt hp.ne' using 1
  unfold first
  norm_num
  field_simp

private theorem secondRule {f g : RFun} {x : ℝ} (hp : 0 < f x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (fun y => first (f y) (g y) (deriv f y) (deriv g y))
      (second (f x) (g x) (deriv f x) (deriv g x)
        (deriv (deriv f) x) (deriv (deriv g) x)) x := by
  have hr := hg.hasDerivAt.fun_div hf.hasDerivAt hp.ne'
  have h := ((hr.const_mul 2).fun_mul hg'.hasDerivAt).sub ((hr.fun_pow 2).fun_mul hf'.hasDerivAt)
  convert h using 1
  · rfl
  unfold second first
  norm_num
  field_simp
  ring

private theorem weight (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * t) * (-2)) t := by
  simpa using ((hasDerivAt_id' t).const_mul (-2)).exp

variable {V : Lift} {z t : ℝ}

private theorem Jet.heatZ (h : Jet V z t) :
    HasDerivAt (fun u => heatDen V u t)
      (first (V z t) (atLog V z t) (az V z t) (az (atLog V) z t)) z :=
  firstRule h.pos h.dz h.dzr

private theorem Jet.heatZZ (h : Jet V z t) (hz : ∀ᶠ u in 𝓝 z, Jet V u t) :
    HasDerivAt (fun u => az (heatDen V) u t)
      (second (V z t) (atLog V z t) (az V z t) (az (atLog V) z t)
        (az (az V) z t) (az (az (atLog V)) z t)) z := by
  apply (secondRule (f := fun u => V u t) (g := fun u => atLog V u t)
    h.pos h.dz h.dzr h.dzz h.dzzr).congr_of_eventuallyEq
  filter_upwards [hz] with u hu using hu.heatZ.deriv

private theorem Jet.radT (h : Jet V z t) :
    HasDerivAt (radDen V z)
      (Real.exp (-2*t) * (first (V z t) (atLog V z t) (atLog V z t)
        (atLog (atLog V) z t) - 2 * heatDen V z t)) t := by
  have d : HasDerivAt (heatDen V z)
      (first (V z t) (atLog V z t) (atLog V z t) (atLog (atLog V) z t)) t :=
    firstRule h.pos h.dr h.drr
  convert (weight t).fun_mul d using 1
  · rfl
  ring

private theorem Jet.radTT (h : Jet V z t) (ht : ∀ᶠ u in 𝓝 t, Jet V z u) :
    HasDerivAt (atLog (radDen V) z)
      (Real.exp (-2*t) * (second (V z t) (atLog V z t) (atLog V z t)
        (atLog (atLog V) z t) (atLog (atLog V) z t) (atLog (atLog (atLog V)) z t) -
        4 * first (V z t) (atLog V z t) (atLog V z t) (atLog (atLog V) z t) +
        4 * heatDen V z t)) t := by
  have d := firstRule (f := V z) (g := atLog V z) h.pos h.dr h.drr
  have e := secondRule (f := V z) (g := atLog V z) h.pos h.dr h.drr h.drr h.drrr
  have hat := (weight t).fun_mul (e.sub (d.const_mul 2))
  have heq : atLog (radDen V) z =ᶠ[𝓝 t]
      (fun x => Real.exp (-2*x) * (first (V z x) (atLog V z x) (atLog V z x)
        (atLog (atLog V) z x) - 2 * heatDen V z x)) := by
    filter_upwards [ht] with u hu using hu.radT.deriv
  convert hat.congr_of_eventuallyEq heq using 1
  simp only [show atLog = fun V z => deriv (V z) from rfl, heatDen, den, Pi.sub_apply]
  ring



/-- The first two z derivatives exist under the local classical jet condition. -/
theorem Jet.heatDen_derivatives (h : Jet V z t) (hz : ∀ᶠ u in 𝓝 z, Jet V u t) :
    DifferentiableAt ℝ (fun u => heatDen V u t) z ∧
    DifferentiableAt ℝ (fun u => az (heatDen V) u t) z :=
  ⟨h.heatZ.differentiableAt, (h.heatZZ hz).differentiableAt⟩

/-- Both logarithmic derivatives in the radial divergence term are classical. -/
theorem Jet.radDen_derivatives (h : Jet V z t) (ht : ∀ᶠ u in 𝓝 t, Jet V z u) :
    DifferentiableAt ℝ (radDen V z) t ∧ DifferentiableAt ℝ (atLog (radDen V) z) t :=
  ⟨h.radT.differentiableAt, (h.radTT ht).differentiableAt⟩

private theorem squares {a b d k u v m n w : ℝ} (ha : 0 < a)
    (hv : m + w * (d + b) = 0) (hd : n + w * (k + d) = 2 * w * (d + b)) :
    second a b u v m n +
      w * (second a b b d d k - 4 * first a b b d + 4 * (b^2/a)) +
      w * (first a b b d - 2 * (b^2/a)) =
    2/a * (v - b/a*u)^2 + w * (2/a * (d - b - b/a*b)^2 + 4 * (b^2/a)) := by
  rw [show m = -(w * (d + b)) by linarith, show n = w * (d + 2*b - k) by linarith]
  unfold second first
  field_simp
  ring

/-- The radial Bochner identity. The curvature term is the last square. -/
theorem Jet.bochner (h : Jet V z t)
    (hz : ∀ᶠ u in 𝓝 z, Jet V u t) (ht : ∀ᶠ u in 𝓝 t, Jet V z u) :
    az (az (heatDen V)) z t + atLog (atLog (radDen V)) z t + atLog (radDen V) z t =
    2 / V z t * (az (atLog V) z t - atLog V z t / V z t * az V z t)^2 +
    Real.exp (-2*t) * (2 / V z t * (atLog (atLog V) z t - atLog V z t -
      atLog V z t / V z t * atLog V z t)^2 + 4 * (atLog V z t ^ 2 / V z t)) := by
  change deriv (fun u => az (heatDen V) u t) z +
    deriv (atLog (radDen V) z) t + deriv (radDen V z) t = _
  rw [(h.heatZZ hz).deriv, (h.radTT ht).deriv, h.radT.deriv]
  exact squares h.pos h.harmonic h.differentiated

/-- Explicit lower bound from radial curvature, before integration. -/
theorem Jet.radial_gain (h : Jet V z t)
    (hz : ∀ᶠ u in 𝓝 z, Jet V u t) (ht : ∀ᶠ u in 𝓝 t, Jet V z u) :
    4 * radDen V z t ≤
      az (az (heatDen V)) z t + atLog (atLog (radDen V)) z t + atLog (radDen V) z t := by
  rw [h.bochner hz ht, mul_add]
  change 4 * (Real.exp (-2*t) * (atLog V z t ^ 2 / V z t)) ≤ _
  rw [mul_left_comm 4]
  exact le_add_of_nonneg_of_le (by have := h.pos; positivity)
    (le_add_of_nonneg_left (by have := h.pos; positivity))

theorem Jet.subharmonic_at (h : Jet V z t)
    (hz : ∀ᶠ u in 𝓝 z, Jet V u t) (ht : ∀ᶠ u in 𝓝 t, Jet V z u) :
    0 ≤ az (az (heatDen V)) z t + atLog (atLog (radDen V)) z t + atLog (radDen V) z t := by
  rw [h.bochner hz ht]
  have hv := h.pos
  positivity

/-- Interior pointwise subharmonicity, after the change of variable t = log r. -/
theorem Jet.subharmonic (h : ∀ u x, 0 < u → Jet V u x) (hz : 0 < z) :
    0 ≤ az (az (heatDen V)) z t + atLog (atLog (radDen V)) z t + atLog (radDen V) z t :=
  (h z t hz).subharmonic_at
    ((lt_mem_nhds hz).mono (fun u hu => h u t hu))
    (Eventually.of_forall fun x => h z x hz)

end DSQG.Fisher

