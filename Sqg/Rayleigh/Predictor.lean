/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Rayleigh.Jet

/-!
# Finite predictors at a smooth terminal trace

The time polynomial need not solve the dissipative equation. Its residual
has an arbitrarily high prescribed order of vanishing at the endpoint.
-/

@[expose] public section
noncomputable section
namespace DSQG.Rayleigh

open Set

variable {a b : Field} {f g : History} {β ν T : ℝ}

private theorem rhs_increment (ha : Datum a) (hb : Datum b) (β ν r : ℝ) :
    rhs β ν (a + r • b) = rhs β ν a + r •
      (adv (a + r • b) b + adv b a - damp β ν b) := by
  have hr := datum_smul r hb
  have hc := datum_add ha hr
  funext k
  simp only [rhs, adv_add_right hc.2 ha.2 hr.2, adv_add_left ha.2 hr.2 ha.2,
    adv_scale_right, adv_scale_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Complex.real_smul, damp]
  ring

private theorem deriv_correction {e d : History} {n : ℕ} {t : ℝ} {k : Mode}
    (hd : HasDerivAt (fun s => (((n:ℝ)+1)⁻¹ • e s) k) (d t k) t) :
    HasDerivAt (fun s => ((T-s)^(n+1) • (((n:ℝ)+1)⁻¹ • e s)) k)
      ((T-t)^(n+1) • d t k - (T-t)^n • e t k) t := by
  have h := (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).pow (n+1)).smul hd
  have hc : ((↑(n+1) : ℝ) * (T-t)^(n+1-1) * (0-1)) * ((n:ℝ)+1)⁻¹ = -((T-t)^n) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
    ring
  simp only [Pi.smul_apply, Pi.sub_apply, ← mul_smul, hc, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- Match the endpoint value, leaving only a residual `(T-t)^n • e t` with
rapidly decreasing coefficients uniformly up to and including `T`. -/
theorem exists_predictor (T : ℝ) (hb : 0 < β) (hu : β ≤ 1) (ν : ℝ)
    (ha : Datum a) (n : ℕ) :
    ∃ f e : History, Jet T f ∧ Jet T e ∧ f T = a ∧ ∀ t k,
      HasDerivAt (fun s => f s k) (rhs β ν (f t) k + (T-t)^n • e t k) t := by
  induction n with
  | zero =>
    have h : Jet T (fun _ => a) := Jet.const ha
    refine ⟨_,_,h,(h.vectorField hb hu ν).scale (-1),rfl,?_⟩
    intro t k
    simpa using hasDerivAt_const t (a k)
  | succ n ih =>
    obtain ⟨f,e,hf,he,hT,h⟩ := ih
    let u := fun s => ((n:ℝ)+1)⁻¹ • e s
    have hu' : Jet T u := he.scale _
    obtain ⟨d,hd,hd'⟩ := hu'.derivative
    let F := fun s => f s + (T-s)^(n+1) • u s
    have hF : Jet T F := hf.add (hu'.power _)
    refine ⟨_,_,hF,hd.sub (((hF.transport hu').add (hu'.transport hf)).sub
      (hu'.damping hb hu ν)),?_,?_⟩
    · simp [F, hT]
    · intro t k
      have h' := (h t k).add (deriv_correction (T:=T) (e:=e) (n:=n) (hd' t k))
      convert h' using 1
      dsimp only [F]
      rw [rhs_increment (hf.datum t) (hu'.datum t)]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
      ring

end DSQG.Rayleigh
