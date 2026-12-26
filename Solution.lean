/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Spec
public import Sqg.Directed.Characterization
public import Sqg.DirectedExample.Persist
public import Sqg.Shear.Physical
public import Sqg.Shear.Sharpness
public import Sqg.Odd.Barrier
public import Sqg.Anisotropic.Global
public import Sqg.Anisotropic.StretchExample
public import Sqg.Adaptive.Floor
public import Sqg.Adaptive.Series
public import Sqg.Applications
public import Sqg.Power.SumRates
public import Sqg.Floor.WeightedRate

/-! Proofs of the independent statements. -/
public section
noncomputable section
namespace PeriodicSQG
open DSQG Set Filter Topology
variable {β ν T S : ℝ} {φ : X → ℝ} {θ : Path}

private theorem coefficients : fourier = DSQG.coeff := by
  funext f k
  exact (cCoeff_formula (fun z => (f z : ℂ)) k).symm

private theorem initial_iff : admissible φ ↔ SmoothDatum φ :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.smooth, h.periodic, h.mean_zero⟩⟩

private theorem solves_iff : solves β ν φ θ S ↔ ClassicalSolves β ν φ θ S := by
  unfold solves rhs
  rw [coefficients]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
    fun h => ⟨h.pos,h.initial,h.mean_zero,h.smooth,h.periodic,h.equation⟩⟩

private theorem global_iff : globalSolution β ν φ θ ↔ ClassicalGlobal β ν φ θ := by
  simp only [globalSolution, ClassicalGlobal, solves_iff]

private theorem failure_iff : firstFailure β ν φ θ T ↔ ClassicalFiniteMaximal β ν φ θ T := by
  simp only [firstFailure, ClassicalFiniteMaximal, solves_iff]

theorem alternative : Alternative := by
  intro ν hn
  refine ⟨DSQG.Floor.amplitude ν, DSQG.Floor.amplitude_pos hn, ?_⟩
  intro β hb hu φ ha
  have hb' : 0 < β := by linarith only [hb]
  have hp := initial_iff.mp ha
  constructor
  · rcases DSQG.continuation hb' hu hn hp.toDatum with ⟨f,hf⟩ | ⟨T,f,hf,-⟩
    · have h := hf.toClassical hp.toDatum hb' hu
      rw [hp.scalar_coeff] at h
      exact .inl ⟨_,global_iff.mpr h⟩
    · have h := hf.toClassical hp.toDatum hb' hu
      rw [hp.scalar_coeff] at h
      exact .inr ⟨T,_,failure_iff.mpr h⟩
  · intro T θ hf
    have h := failure_iff.mp hf
    obtain ⟨b,-,hs,-,ht,-,hl,hdiv⟩ := h.terminal hp hb hu hn
    unfold Obstruction
    rw [coefficients]
    exact ⟨h.spectral_floor hp hb hu hn,h.log_rate hp hb hu hn,
      DSQG.Floor.Weighted.loglog_rate (h.toSpectral hp hb' hu) hb hu hn,b,hs,ht,hl,hdiv⟩

theorem stability : Stability := by
  intro β ν hb hu hn φ ha B L hi
  rw [coefficients] at hi
  obtain ⟨θ,hθ⟩ := (initial_iff.mp ha).global_of_critical hb hu hn (B := B) (L := L) hi
  exact ⟨_,global_iff.mpr hθ⟩

theorem largeData : LargeData := by
  intro β ν hb hu hn
  obtain ⟨B,hB,h⟩ := DSQG.large_critical_global hb hu hn
  refine ⟨B,hB,fun M hM => ?_⟩
  obtain ⟨m,L,n,hm,hL,hn',hh⟩ := h M hM
  refine ⟨m,L,n,hm,hL,hn',fun R H hR hH => ?_⟩
  obtain ⟨φ,ha,hi,-,he,hM',hs,ht,hz,θ,hθ,hnew⟩ := hh R H hR hH
  rw [coefficients]
  exact ⟨φ,initial_iff.mpr ha,hi,he,hM',hs,ht,hz,θ,global_iff.mpr hθ,hnew⟩

theorem allPowers : AllPowers := by
  intro β ν hb hu hn
  have ha := Power.amplitude_pos hb hn
  have hs := Power.sumFactor_pos hb
  refine ⟨Power.amplitude β ν, Power.amplitude β ν / (2 * Power.sumFactor β),
    Power.amplitude β ν / (4 * Power.sumFactor β), ha, by positivity, by positivity, ?_⟩
  intro φ hφ T θ hθ
  have hf := (failure_iff.mp hθ).toSpectral (initial_iff.mp hφ) hb hu
  obtain ⟨i,hi⟩ := Power.eventually_ready hb hn hf.1 (DSQG.coeff φ)
  obtain ⟨b,-,hs',-,ht,-,hl,hd,hw⟩ := Power.terminal hf hb hu hn
  rw [coefficients]
  refine ⟨⟨i,fun j hj t ht' hv => ?_⟩, Power.rates hf hb hu hn,
    ⟨b,hs',ht,hl,hd,hw⟩, fun _ h0 hm hd' => Power.independent_cutoffs hf hb hu hn h0 hm hd'⟩
  exact Power.pointwise hf hb hu hn j (hi j hj) ht' (hv.trans (Power.width_ge hb hu))

theorem shells : Shells := by
  intro β ν hb hu hn
  have hA := Power.amplitude_pos hb hn
  have hpos := Real.log_pos (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hb)
  refine ⟨Power.Sum.threshold β (Power.amplitude β ν), fun q =>
    Power.shellFactor β q (Power.amplitude β ν) / (2 * Real.log ((2:ℝ)^β)),
    Power.Sum.threshold_pos hb hA, fun _ hq =>
      div_pos (Power.shellFactor_pos hb hq hA) (by positivity), ?_⟩
  intro φ hφ T θ hθ
  have hf := (failure_iff.mp hθ).toSpectral (initial_iff.mp hφ) hb hu
  obtain ⟨b,-,hs,-,ht,-,hl,hd⟩ := Power.terminal_besov hf hb hu hn
  rw [coefficients]
  exact ⟨⟨b,hs,ht,hl,hd⟩,fun _ hq =>
    ⟨Power.besov_rate hf hb hu hn hq,fun _ h0 hm hd' =>
      Power.besov_independent hf hb hu hn hq h0 hm hd'⟩⟩

theorem logarithmic : Logarithmic := by
  intro β hb hu
  obtain ⟨c,hc,h⟩ := Ladder.logarithmic hb hu
  refine ⟨c,hc,?_⟩
  intro ν hn φ hφ T θ hθ
  have hf := (failure_iff.mp hθ).toSpectral (initial_iff.mp hφ) hb hu
  obtain ⟨hJ,htrace⟩ := h hn hf
  obtain ⟨b,_,hs,_,ht,_,_⟩ := hf.nonzero_trace hb hu hn
  rw [coefficients]
  refine ⟨?_,b,hs,ht,?_⟩
  · filter_upwards [hJ] with J hj
    intro t ht' hwindow
    have hp := (half_pos hf.1).trans_le ht'.1
    have hd := (hf.2.1 t hp ht'.2).rapid.atTime (right_mem_Icc.mpr hp.le)
    exact (hj t ht' hwindow).series (Rayleigh.mass_sum hd).summable
  · filter_upwards [htrace b ht] with J hj
    exact hj.series hs

private theorem observed_constants {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ → ℝ, (∀ q, 3 < q → 0 < d q) ∧
    ∀ {β ν : ℝ} {J : ℕ} {a : DSQG.Field}, 0 < ν →
      Summable (fun k => ‖a k‖^2) →
      c * (ν * (Endpoint.scale J)^β) ≤ Adaptive.pulse J a →
      adaptiveBound β ν c d J a := by
  have ex (q : ℝ) : ∃ C : ℝ, 0 < C ∧ (3 < q → ∀ J a, Summable (fun k => ‖a k‖^2) →
      ∃ e : ℝ, HasSum (fun k => Adaptive.logKernel q (Endpoint.scale J) k * ‖a k‖^2) e ∧
        Adaptive.pulse J a ^ 2 ≤ C * e) := by
    by_cases hq : 3 < q
    · obtain ⟨C,hC,h⟩ := Adaptive.pulse_series hq
      exact ⟨C,hC,fun _ => h⟩
    exact ⟨1,one_pos,fun h => (hq h).elim⟩
  choose C hC he using ex
  refine ⟨fun q => c^2 / C q,fun q _ => div_pos (sq_pos_of_pos hc) (hC q),?_⟩
  intro β ν J a hn ha hp
  refine ⟨fun i _ => (Cascade.Wide.Z5_sum_l2 (Endpoint.scale_ge (J-i)) ha).summable,hp,?_⟩
  intro q hq
  obtain ⟨e,hs,h⟩ := he q hq J a ha
  refine ⟨e,hs,?_⟩
  have hk := mul_pos hn
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (Endpoint.scale_ge J)) β)
  have h₂ := (pow_le_pow_left₀ (mul_pos hc hk).le hp 2).trans h
  rw [mul_pow] at h₂
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' (hC q)).mpr h₂

theorem adaptive : AdaptiveObstruction := by
  intro β hb hu
  obtain ⟨c,hc,h⟩ := Adaptive.necessary hb hu
  obtain ⟨d,hd,hh⟩ := observed_constants hc
  refine ⟨c,d,hc,hd,?_⟩
  intro ν hn φ hφ T θ hθ
  have hf := (failure_iff.mp hθ).toSpectral (initial_iff.mp hφ) hb hu
  obtain ⟨hJ,htrace⟩ := h hn hf
  obtain ⟨b,_,hs,_,ht,_,_⟩ := hf.nonzero_trace hb hu hn
  rw [coefficients]
  refine ⟨?_,b,hs,ht,?_⟩
  · filter_upwards [hJ] with J hj
    intro t ht' hwindow
    have hp := (half_pos hf.1).trans_le ht'.1
    have hr := (hf.2.1 t hp ht'.2).rapid.atTime (right_mem_Icc.mpr hp.le)
    exact hh hn (Rayleigh.mass_sum hr).summable (hj t ht' hwindow)
  · filter_upwards [htrace b ht] with J hj
    exact hh hn hs hj

open DSQG.Anisotropic in
theorem oscillatory : Oscillatory := by
  intro β ν hb hu hn F M hF hM L hL A hA
  obtain ⟨hm,hnm,hs⟩ := hM
  rw [coefficients] at hnm hs
  have hs' : ∀ s : Finset Mode, (∑ k ∈ s, (width 1 k + 1) * width 1 k ^ 5 *
      Real.exp (width 1 k) * ‖coeff F k‖) ≤ M := by
    simpa only [width, Nat.cast_one, div_one, labelLength] using hs
  obtain ⟨hp,hi⟩ := stretch_prepared (initial_iff.mp hF) hnm hm hs' hL hn (β := β) hA
  obtain ⟨f,hf⟩ := global_of_prepared hb hu hn hL hp.toDatum hi
  have hg := hf.toClassical hp.toDatum hb hu
  rw [hp.scalar_coeff] at hg
  exact ⟨initial_iff.mpr hp,_,global_iff.mpr hg⟩

open DSQG.Anisotropic DSQG.Anisotropic.StretchExample in
theorem fastTransfer : FastTransfer := by
  have hM : 0 < budget := zero_lt_one.trans_le budget_ge
  refine ⟨(2^50 * budget)⁻¹, by positivity, ?_⟩
  intro β ν hb hu hn L hL A ha hA
  have hl : 0 < L := lt_of_lt_of_le (by decide : (0:ℕ) < 2) hL
  have ha' : A ≠ 0 := abs_pos.mp ha
  have hA' : |A| ≤ speed β ν L / (2^50 * budget) := by
    rwa [speed, div_eq_mul_inv, mul_comm (ν * _)]
  obtain ⟨hp,hi⟩ := prepared hL hn hA'
  obtain ⟨f,hf⟩ := global_of_prepared hb hu hn hL hp.toDatum hi
  have hg := hf.toClassical hp.toDatum hb hu
  rw [hp.scalar_coeff] at hg
  have hw := waves A hl
  have hw0 := absent A hl
  rw [coefficients]
  refine ⟨initial_iff.mpr hp,?_,hw.2,hw0,_,global_iff.mpr hg,?_⟩
  · change coeff (input A L) (0,(L : ℤ)) = _
    simpa only [stretchMode, StretchExample.p, mul_one] using hw.1
  have ht := (hf 1 one_pos).1
  filter_upwards [growth hl ha' ht,Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with t ht' ht''
  have hc : Datum (f t) :=
    ⟨ht.reality t (Ioc_subset_Icc_self ht''), ht.rapid.atTime (Ioc_subset_Icc_self ht'')⟩
  rw [hc.coeff_scalar]
  exact ht'


open DSQG.North in
theorem oddComparison : OddComparison := by
  intro β ν S hb hu hn φ θ h hφ
  have hc := solves_iff.mp h
  have hf := hc.toSpectral hb
  have h₀ : SmoothDatum φ := hc.initial ▸ hc.slice hb (left_mem_Icc.mpr hc.pos.le)
  have ha : anti (coeff φ) := by
    apply scalar_anti h₀.toDatum
    rw [h₀.scalar_coeff]
    exact hφ
  constructor
  · intro t ht x
    have ht' := hc.slice hb ht
    have he := anti_scalar ht'.toDatum.2 (anti_solves hf hb hu hn ha t ht) x
    rw [ht'.scalar_coeff] at he
    exact he
  intro σ B B' hd hi hw t ht x hx
  rw [coefficients] at hw
  have hr := barrier hf hb hu hn ha σ B B' hd (by rw [h₀.scalar_coeff]; exact hi)
    hw t ht x hx
  rw [(hc.slice hb ht).scalar_coeff] at hr
  exact hr


theorem directedTransfer : DirectedTransfer := by
  intro β ν T hb hu hn φ θ ha
  have hd := initial_iff.mp ha
  rw [coefficients, failure_iff]
  constructor
  · exact hd.toDatum.2.energy_series (m := 0) (w := fun _ => 1)
      (by intro k; simp [weight])
  · simp only [solves_iff]
    unfold netBursts
    rw [coefficients]
    exact DSQG.Directed.physical_iff hd hb hu hn

theorem transientTransfer : TransientTransfer := by
  intro β ν hb hu hn L
  obtain ⟨φ,θ,hd,hg,h⟩ := DirectedExample.large_global hb hu hn L
  refine ⟨φ,θ,initial_iff.mpr hd,global_iff.mpr hg,?_⟩
  rw [coefficients]
  filter_upwards [h,Icc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht hit
  exact ⟨DSQG.Directed.signedHigh_summable
    ((((hg 1 one_pos).1.toSpectral hb).datum_at hit).2) 0 DirectedExample.q,ht⟩

theorem shearStability : ShearStability := by
  intro β ν h A hb hu hn hh ht φ ha
  have hd := initial_iff.mp ha
  rw [coefficients]
  refine ⟨hd.toDatum.2.energy_series (m := 0) (w := fun _ => 1) (by intro k; simp [weight]),
    (Shear.H_sum hd.toDatum.2 hh ht).summable, fun hi => ?_⟩
  obtain ⟨θ,hθ,hdec⟩ := Shear.physical (h := h) (A := A) hd hb hu hn hi
  exact ⟨θ,global_iff.mpr hθ,hdec⟩

theorem shearWaves : ShearWaves := by
  intro β ν h hb hu hn hh ht
  obtain ⟨hm,hd,ha,hk,hz,θ,hθ,hg⟩ := Shear.waves_physical hb hu hn hh ht
  rw [coefficients]
  exact ⟨hm,hd,initial_iff.mpr ha,hk,hz,θ,global_iff.mpr hθ,hg⟩

theorem shearRise : ShearRise := by
  intro β ν h m ε hb hu hn hh ht hm he n hi p hp hdrive
  obtain ⟨φ,θ,hs,hg,hw⟩ := Shear.Sharpness.global_rise hb hu hn hh ht hi hp rfl hm hdrive he
  rw [coefficients]
  exact ⟨φ,θ,initial_iff.mpr hs,global_iff.mpr hg,hw⟩

end PeriodicSQG
