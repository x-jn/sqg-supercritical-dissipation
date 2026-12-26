/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Sqg.Shear.UnitKernel
public import Sqg.Shear.Sym
public import Sqg.Scaling
import Mathlib.Tactic.FieldSimp

/-! # A sharpness check on a real six-mode field

The signs of all supported, nondegenerate triads agree. This checks that
the powers of h in the individual unit estimate remain necessary for the
full instantaneous energy production, even with arbitrarily small off-unit
energy. No dynamical singularity assertion is involved.
-/

@[expose] public section
noncomputable section
namespace DSQG.Shear.Sharpness
open DSQG.Directed

variable {p q i j k : Mode} {h β d : ℝ}

private def side (p q : Mode) : Finset Mode := {p,q,third p q}

private def full (p q : Mode) : Finset Mode := side p q ∪ (side p q).image Neg.neg

private lemma member : k ∈ full p q ↔ k ∈ side p q ∨ -k ∈ side p q := by
  rw [full,Finset.mem_union,Finset.mem_image]
  exact or_congr_right (
    ⟨fun ⟨l,hl,he⟩ => by rw [← he,neg_neg]; exact hl,fun hk => ⟨-k,hk,neg_neg k⟩⟩)

private lemma size (p q : Mode) : (full p q).card ≤ 6 := by
  have hs : (side p q).card ≤ 3 := by
    unfold side
    have h₁ := Finset.card_insert_le p ({q,third p q}:Finset Mode)
    have h₂ := Finset.card_insert_le q ({third p q}:Finset Mode)
    rw [Finset.card_singleton] at h₂
    omega
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hs
    (Finset.card_image_le.trans hs)).trans (by decide))

private def packet (p q : Mode) (d : ℝ) : Field :=
  fun k => if k ∈ full p q then if radius k = 1 then 1 else (d:ℂ) else 0

private lemma reflected (p q k : Mode) (d : ℝ) : packet p q d (-k) = packet p q d k := by
  simp [packet,member,or_comm]

private lemma datum (d : ℝ) (hp : radius p = 1) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) : Datum (packet p q d) := by
  have hzero : (0:Mode) ∉ side p q := by
    simp only [side,Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e|e)
    · rw [← e,radius_zero] at hp
      exact zero_ne_one hp
    · rw [← e,radius_zero] at hq
      norm_num at hq
    · rw [← e,radius_zero] at hr
      norm_num at hr
  refine ⟨⟨by simp [packet,member,hzero],fun k => ?_⟩,fun _ => ?_⟩
  · rw [reflected]
    unfold packet
    split_ifs <;> simp
  · exact summable_of_ne_finset_zero (s := full p q) (fun k hk => by simp [packet,hk])

private lemma moment (p q : Mode) (d : ℝ) (v : Mode → ℝ) :
    energy v (packet p q d) = ∑ k ∈ full p q, v k * ‖packet p q d k‖^2 :=
  tsum_eq_sum (fun k hk => by simp [packet,hk])

private lemma moment_le {v : Mode → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ k, v (-k) = v k)
    (hp : v p * ‖packet p q d p‖^2 ≤ C) (hq : v q * ‖packet p q d q‖^2 ≤ C)
    (hr : v (third p q) * ‖packet p q d (third p q)‖^2 ≤ C) :
    energy v (packet p q d) ≤ 6*C := by
  have h (k : Mode) (hk : k ∈ full p q) : v k * ‖packet p q d k‖^2 ≤ C := by
    simp only [member,side,Finset.mem_insert,Finset.mem_singleton,neg_eq_iff_eq_neg] at hk
    rcases hk with (rfl|rfl|rfl)|(rfl|rfl|rfl)
    · exact hp
    · exact hq
    · exact hr
    · simpa only [hv,reflected] using hp
    · simpa only [hv,reflected] using hq
    · simpa only [hv,reflected] using hr
  rw [moment]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size p q) hC

private def label (p q k : Mode) := wedge p k + wedge k q

private lemma labels (hi : i ∈ side p q) :
    label p q i = wedge p q ∨ label p q i = -2 * wedge p q := by
  simp only [side,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · left; unfold label wedge; ring
  · left; unfold label wedge; ring
  · right; simp [label,wedge,third]; ring

private lemma exclude (hd : wedge p q ≠ 0) (hi : i ∈ side p q) (hj : j ∈ side p q)
    (he : label p q k = label p q i - label p q j) : k ∉ side p q := by
  intro hk
  apply hd
  rcases labels hi with hu | hu <;> rcases labels hj with hv | hv <;>
    rcases labels hk with hw | hw <;> linarith only [he,hu,hv,hw]

private lemma mixed (h d : ℝ) (hd : wedge p q ≠ 0) (hi : i ∈ side p q) (hj : j ∈ side p q) :
    triad h (packet p q d) i (-j) = 0 := by
  have ha : third i (-j) ∉ side p q := exclude hd hj hi (by simp [label,third,wedge]; ring)
  have hb : -third i (-j) ∉ side p q := exclude hd hi hj (by simp [label,third,wedge]; ring)
  have hz : packet p q d (third i (-j)) = 0 := by simp [packet,member,ha,hb]
  simp [triad,Directed.phase,hz]

private lemma parallel_side (h : ℝ) (a : Field) (hi : i ∈ side p q) (hj : j ∈ side p q) :
    triad h a i j = 0 ∨ triad h a i j = triad h a p q := by
  have diag (k : Mode) : triad h a k k = 0 := by
    have hw : wedge k k = 0 := by unfold wedge; ring
    simp [triad,hw]
  have hpq : third q p = third p q := by rw [third,third,add_comm]
  have hpr : triad h a p (third p q) = triad h a p q := by
    rw [← hpq,triad_cycle,triad_swap h a p q]
  have hrp := (triad_swap h a p (third p q)).trans hpr
  have hqr := triad_cycle h a p q
  have hrq := (triad_swap h a q (third p q)).trans hqr
  have hqp := triad_swap h a p q
  simp only [side,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  · exact Or.inl (diag _)
  · exact Or.inr rfl
  · exact Or.inr hpr
  · exact Or.inr hqp
  · exact Or.inl (diag _)
  · exact Or.inr hqr
  · exact Or.inr hrp
  · exact Or.inr hrq
  · exact Or.inl (diag _)

private lemma reflect_triad (h d : ℝ) (p q i j : Mode) :
    triad h (packet p q d) (-i) (-j) = triad h (packet p q d) i j := by
  have ht : third (-i) (-j) = -third i j := by ext <;> simp [third,add_comm]
  have hw (k : Mode) : w h (-k) = w h k := by simp [w,gap,rho_neg]
  have he : wedge (-i) (-j) = wedge i j := by simp [wedge]
  simp only [triad,Directed.phase,coeff,ht,hw,he,radius_neg,reflected]

private lemma classify (h d : ℝ) (hd : wedge p q ≠ 0) (i j : Mode) :
    triad h (packet p q d) i j = 0 ∨
    triad h (packet p q d) i j = triad h (packet p q d) p q := by
  by_cases hi : i ∈ full p q
  · by_cases hj : j ∈ full p q
    · rcases member.mp hi with hi|hi <;> rcases member.mp hj with hj|hj
      · exact parallel_side h _ hi hj
      · exact Or.inl (by simpa only [neg_neg] using mixed h d hd hi hj)
      · left
        rw [triad_swap h _ j i]
        simpa only [neg_neg] using mixed h d hd hj hi
      · rw [← reflect_triad]
        exact parallel_side h _ hi hj
    · left
      have hz : packet p q d j = 0 := by simp [packet,hj]
      simp [triad,Directed.phase,hz]
  · left
    have hz : packet p q d i = 0 := by simp [packet,hi]
    simp [triad,Directed.phase,hz]

private lemma noncancel (hh : 0 < h) (ht : h ≤ 1/4) (hd : wedge p q ≠ 0)
    (ha : Datum (packet p q d)) :
    |triad h (packet p q d) p q| ≤ 6 * |transfer h (packet p q d)| := by
  let a := packet p q d
  have hs := triad_sum ha hh ht
  rcases le_total 0 (triad h a p q) with hl|hl
  · have hm : triad h a p q ≤ 6 * transfer h a := by
      refine (hs.summable.le_tsum (p,q) (fun v _ => ?_)).trans_eq hs.tsum_eq
      rcases classify h d hd v.1 v.2 with e|e
      · exact e.ge
      · exact hl.trans_eq e.symm
    exact (abs_of_nonneg hl).le.trans (hm.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
  · have hm : -triad h a p q ≤ -(6 * transfer h a) := by
      refine (hs.neg.summable.le_tsum (p,q) (fun v _ => ?_)).trans_eq hs.neg.tsum_eq
      apply neg_nonneg.mpr
      rcases classify h d hd v.1 v.2 with e|e
      · exact e.le
      · exact e.le.trans hl
    rw [abs_of_nonpos hl]
    exact hm.trans (by linarith only [neg_le_abs (transfer h a)])

private lemma point_values (d : ℝ) (hp : radius p = 1) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) :
    packet p q d p = 1 ∧ packet p q d q = (d:ℂ) ∧ packet p q d (third p q) = (d:ℂ) := by
  simp [packet,member,side,hp,hq.ne',hr.ne']

private lemma packet_bounds (hh : 0 < h) (ht : h ≤ 1/4)
    (hd : 0 < d) (hd' : d ≤ 1) (hp : radius p = 1) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) (hf : rho h q = 1) :
    mass (packet p q d) ≤ 6 ∧ transverse (packet p q d) (if p.2 = 0 then 0 else 1) ∧
      H h (packet p q d) ≤ 384*d^2 ∧ 0 < Z β h (packet p q d) ∧
      Z β h (packet p q d) ≤ 6*linear β h (packet p q d) p q := by
  obtain ⟨ap,aq,ar⟩ := point_values d hp hq hr
  have hnorm (k : Mode) : ‖packet p q d k‖ ≤ 1 := by
    unfold packet
    split_ifs <;> simp [Complex.norm_real,abs_of_pos hd,hd']
  have he (k : Mode) : w h (-k) = w h k := by simp [w,gap,rho_neg]
  have hu : w h p = 0 := by simp [w,gap,hp]
  have hy : 0 < w h q * radius q ^ β * ‖packet p q d q‖^2 := by
    have hg : 0 < gap q := by linarith only [gap_lower hq]
    have hx := Real.rpow_pos_of_pos (zero_lt_one.trans hq) β
    rw [aq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,w,hf]
    positivity
  have hl (k : Mode) : 0 ≤ loss β h (packet p q d) k :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_nonneg _) _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hm (k : Mode) : 1 * ‖packet p q d k‖^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hnorm k) 2
    simpa only [mass,mul_one] using moment_le (v := fun _ => 1) zero_le_one
      (fun _ => rfl) (hm p) (hm q) (hm (third p q))
  · intro k hk hx
    split
    · rename_i hpx
      have hsingle (l : Mode) (hl : radius l = 1) (hl' : l.2 ≠ 0) : l ∉ side p q := by
        simp only [side,Finset.mem_insert,Finset.mem_singleton]
        rintro (e|e|e)
        · exact hl' (by rw [e,hpx])
        · rw [e] at hl
          exact hq.ne hl.symm
        · rw [e] at hl
          exact hr.ne hl.symm
      have h₁ := hsingle k hk hx
      have h₂ := hsingle (-k) (by rw [radius_neg,hk]) (by simpa using hx)
      simp [packet,member,h₁,h₂]
    · exact hnorm k
  · have hρ : rho h (third p q) ≤ 2 := by
      have ha := abs_le.mp ((rho_diff hh p q).trans_eq (rho_unit ht hp))
      linarith only [ha.2,hf]
    have h0 (k : Mode) (hρ : rho h k ≤ 2) (ha : packet p q d k = (d:ℂ)) :
        w h k * ‖packet p q d k‖^2 ≤ 64*d^2 := by
      rw [ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,w]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (mul_le_of_le_one_left (pow_nonneg (rho_pos h k).le 6) (gap_le k)).trans
        ((pow_le_pow_left₀ (rho_pos h k).le hρ _).trans_eq (by norm_num))
    have hc : 0 ≤ 64*d^2 := by positivity
    have he' := moment_le hc he (by rw [hu,zero_mul]; exact hc)
      (h0 q (by linarith only [hf]) aq) (h0 _ hρ ar)
    exact he'.trans_eq (by ring)
  · rw [Z,moment]
    have hpos (k : Mode) : 0 ≤ w h k * radius k ^ β * ‖packet p q d k‖^2 := mul_nonneg
      (mul_nonneg (w_nonneg _ _) (Real.rpow_nonneg (radius_nonneg _) _)) (sq_nonneg _)
    exact hy.trans_le (Finset.single_le_sum (fun k _ => hpos k) (by simp [member,side] : q ∈ full p q))
  · have h0 (k : Mode) (hk : 1 < radius k) :
        w h k * radius k^β * ‖packet p q d k‖^2 ≤ loss β h (packet p q d) k := by
      have hn := Real.rpow_nonneg (radius_nonneg k) β
      have hw := rho_pos h k
      rw [w,loss,amp,ite_eq_left hk]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg hw.le 6) (gap_le k)) hn)
        (sq_nonneg _)).trans_eq (by ring)
    rw [linear,ite_eq_left hp]
    have hpos := add_nonneg (hl q) (hl (third p q))
    apply moment_le (v := fun k => w h k * radius k ^ β) hpos
    · intro k
      rw [he,radius_neg]
    · rw [hu,zero_mul,zero_mul]
      exact hpos
    · exact (h0 q hq).trans (le_add_of_nonneg_right (hl _))
    · exact (h0 _ hr).trans (le_add_of_nonneg_left (hl q))

private lemma opposite (h : ℝ) (a : Field) : transfer h (-a) = -transfer h a := by
  have hv (k : Mode) : adv (-a) (-a) k = adv a a k := by
    unfold adv
    exact tsum_congr (fun p => by simp [interaction])
  rw [transfer,transfer,← tsum_neg]
  exact tsum_congr fun k => by simp [pair,hv]; ring

private lemma datum_neg {a : Field} (ha : Datum a) : Datum (-a) := by
  refine ⟨⟨by simp [ha.1.1],fun k => ?_⟩,fun m => ?_⟩
  · simp [ha.1.2]
  · simpa using ha.2 m

private lemma choose_sign (h : ℝ) {a : Field} (ha : Datum a) :
    ∃ b : Field, Datum b ∧ (∀ k, ‖b k‖ = ‖a k‖) ∧ transfer h b = |transfer h a| := by
  rcases le_total 0 (transfer h a) with hp | hn
  · exact ⟨a,ha,fun _ => rfl,(abs_of_nonneg hp).symm⟩
  · exact ⟨-a,datum_neg ha,fun _ => by simp,(opposite _ _).trans (abs_of_nonpos hn).symm⟩

/-- Real trigonometric polynomial inputs, with arbitrarily small off-unit
energy, exhibiting the two orders even after the entire triad summation. -/
private theorem sharp_packet {n : ℕ} (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h)
    (ht : h ≤ 1/4) (hn : h * (n:ℝ) = 1) (hp : p = (1,0) ∨ p = (0,1))
    (hq : q = ((n:ℤ),1)) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ b : Field, Datum b ∧ (∀ k, ‖b k‖ = ‖packet p q d k‖) ∧ mass b ≤ 6 ∧
      transverse b (if p.2 = 0 then 0 else 1) ∧ H h b ≤ 384*d^2 ∧ 0 < Z β h b ∧
      lin β h 3 (if p.2 = 0 then 0 else 1) * Z β h b ≤ (2:ℝ)^20 * transfer h b := by
  have hn' : 4 ≤ (n:ℝ) := by
    linarith only [hn,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]
  have hunit : radius p = 1 := by rcases hp with rfl|rfl <;> norm_num [radius]
  have hf : rho h q = 1 := by norm_num [rho,hq,hn]
  have hy : (n:ℝ) ≤ radius q := by simpa [hq] using abs_fst_le_radius q
  have hz : radius q ≤ 1 + radius (third p q) := by
    have h0 := radius_add_le p (third p q)
    rw [← radius_neg (p + third p q)] at h0
    change radius (third p (third p q)) ≤ _ at h0
    rwa [third_twice,hunit] at h0
  have hy₁ : 1 < radius q := by linarith only [hn',hy]
  have hz₁ : 1 < radius (third p q) := by linarith only [hn',hy,hz]
  have hw : wedge p q ≠ 0 := by
    have hn0 : n ≠ 0 := fun he => by simp [he] at hn
    rcases hp with rfl|rfl <;> norm_num [wedge,hq,hn0]
  let a := packet p q d
  let Y : ℝ := if p.2 = 0 then 0 else 1
  have ha := datum d hunit hy₁ hz₁
  obtain ⟨ap,aq,ar⟩ := point_values d hunit hy₁ hz₁
  obtain ⟨_,hk⟩ := unit_kernel_lower hb hu hh ht hn hp hq a hd ap aq ar
  obtain ⟨hm,hy',hH,hZ,hL⟩ := packet_bounds (β := β) hh ht hd hd' hunit hy₁ hz₁ hf
  have hc : |triad h a p q| ≤ 6 * |transfer h a| := noncancel hh ht hw ha
  have hY : 0 ≤ Y := by unfold Y; split <;> norm_num
  have hα := mul_nonneg hY (zero_le_one.trans (alpha_ge hu hh ht))
  have hlin : 0 ≤ lin β h 1 Y := add_nonneg (by positivity) hα
  have hlin3 : lin β h 3 Y ≤ 3 * lin β h 1 Y := by unfold lin; linarith only [hα]
  obtain ⟨b,hb',he,hprod⟩ := choose_sign h ha
  refine ⟨b,hb',he,?_⟩
  rw [hprod]
  have henergy (v : Mode → ℝ) : energy v b = energy v a := by
    unfold energy
    exact tsum_congr (fun k => by rw [he])
  rw [show mass b = mass a from henergy _,show H h b = H h a from henergy _,
    show Z β h b = Z β h a from henergy _]
  refine ⟨hm,fun k hk hx => (he k).le.trans (hy' k hk hx),hH,hZ,?_⟩
  calc
    _ ≤ (3 * lin β h 1 Y) * (6 * linear β h a p q) :=
      mul_le_mul hlin3 hL hZ.le (by positivity)
    _ = 18 * (lin β h 1 Y * linear β h a p q) := by ring
    _ ≤ 18 * ((2:ℝ)^13 * |triad h a p q|) :=
      mul_le_mul_of_nonneg_left hk (by norm_num)
    _ ≤ _ := by linarith only [hc,abs_nonneg (transfer h a)]



theorem sharp_total {n : ℕ} (hb : 0 < β) (hu : β ≤ 1) (hh : 0 < h)
    (ht : h ≤ 1/4) (hn : h * (n:ℝ) = 1) (hp : p = (1,0) ∨ p = (0,1))
    (hq : q = ((n:ℤ),1)) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ φ : Point → ℝ, SmoothDatum φ ∧ mass (DSQG.coeff φ) ≤ 6 ∧
      transverse (DSQG.coeff φ) (if p.2 = 0 then 0 else 1) ∧
      H h (DSQG.coeff φ) ≤ 384*d^2 ∧ 0 < Z β h (DSQG.coeff φ) ∧
      lin β h 3 (if p.2 = 0 then 0 else 1) * Z β h (DSQG.coeff φ) ≤
        (2:ℝ)^20 * transfer h (DSQG.coeff φ) := by
  obtain ⟨b,hb',-,hrest⟩ := sharp_packet hb hu hh ht hn hp hq hd hd'
  refine ⟨scalar b,hb'.toSmoothDatum,?_⟩
  rwa [hb'.coeff_scalar]

open Set Filter Topology
variable {ν m : ℝ} {a : Field} {f : History}

private lemma norm_scale (hm : 0 < m) (a : Field) (k : Mode) :
    ‖scaleField m a k‖ = m * ‖a k‖ := by
  rw [scaleField,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]

private lemma energy_scale (hm : 0 < m) (a : Field) (v : Mode → ℝ) :
    energy v (scaleField m a) = m^2 * energy v a := by
  rw [energy,energy,← tsum_mul_left]
  exact tsum_congr (fun k => by rw [norm_scale hm]; ring)

private lemma transfer_scale (hh : 0 < h) (ht : h ≤ 1/4) (m : ℝ) (ha : Datum a) :
    transfer h (scaleField m a) = m^3 * transfer h a := by
  have hp (i j : Mode) : Directed.phase (scaleField m a) i j = m^3 * Directed.phase a i j := by
    unfold Directed.phase scaleField
    rw [show (m:ℂ) * a i * ((m:ℂ)*a j) * ((m:ℂ)*a (third i j)) =
      ((m^3 : ℝ):ℂ) * (a i * a j * a (third i j)) by rw [Complex.ofReal_pow]; ring,
      Complex.re_ofReal_mul]
  have hs := (triad_sum ha hh ht).mul_left (m^3)
  have hc : HasSum (fun v : Mode × Mode => triad h (scaleField m a) v.1 v.2)
      (m^3 * (6 * transfer h a)) := by
    refine hs.congr_fun fun v => ?_
    rw [triad,triad,hp]
    ring
  linarith only [hc.unique (triad_sum (ha.scale m) hh ht)]

private lemma inner_pair (x y : ℂ) : inner ℝ x y = pair x y := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

private lemma damped (x y : ℂ) (r : ℝ) :
    pair x (y - (r : ℂ) * x) = pair x y - r * ‖x‖^2 := by
  have h : pair x x = ‖x‖^2 := by rw [← inner_pair,real_inner_self_eq_norm_sq]
  rw [← h]
  unfold pair
  rw [mul_sub,Complex.sub_re,mul_left_comm (star x) (r : ℂ) x,Complex.re_ofReal_mul]

/-- Finite testing at t = 0 avoids endpoint termwise differentiation of the
whole series. The discarded contributions are nonnegative at positive times. -/
private lemma initial_rise (hf : Solves β ν a f 1) (hh : 0 < h) (ht : h ≤ 1/4)
    (s : Finset Mode) (hs : ∀ k ∉ s, a k = 0) (hpos : ν * Z β h a < transfer h a) :
    ∀ᶠ t in 𝓝[>] 0, H h a < H h (f t) := by
  let G (t : ℝ) := ∑ k ∈ s, w h k * ‖f t k‖^2
  let D (k : Mode) := w h k * (2 * pair (a k) (rhs β ν a k))
  have hmode (k : Mode) : HasDerivWithinAt (fun t => w h k * ‖f t k‖^2) (D k) (Icc 0 1) 0 := by
    have he := hf.mode_deriv 0 (left_mem_Icc.mpr zero_le_one) k
    rw [hf.initial] at he
    simpa only [D,inner_pair,hf.initial] using he.norm_sq.const_mul (w h k)
  have hd : HasDerivWithinAt G (∑ k ∈ s, D k) (Icc 0 1) 0 :=
    HasDerivWithinAt.fun_sum (A := fun k t => w h k * ‖f t k‖^2) (fun k _ => hmode k)
  have ht' : transfer h a = ∑ k ∈ s, w h k * pair (a k) (adv a a k) :=
    tsum_eq_sum (fun k hk => by simp [hs k hk,pair])
  have hz : Z β h a = ∑ k ∈ s, w h k * radius k ^ β * ‖a k‖^2 :=
    tsum_eq_sum (fun k hk => by simp [hs k hk])
  have he : ∑ k ∈ s, D k = 2 * (transfer h a - ν * Z β h a) := by
    rw [ht',hz,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold D
    rw [rhs,damped,decayRate]
    ring
  rw [he] at hd
  have hl := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0:ℝ) ∉ Ioc 0 1 by simp)).mp (hd.mono Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hl
  have h0 : G 0 = H h a := by
    unfold G
    rw [hf.initial]
    exact (tsum_eq_sum (fun k hk => by simp [hs k hk])).symm
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hw,hl.eventually (lt_mem_nhds (mul_pos (by norm_num) (sub_pos.mpr hpos)))]
    with t htime hder
  rw [slope_def_field,h0,sub_zero] at hder
  have hj := (lt_div_iff₀ htime.1).mp hder
  rw [zero_mul] at hj
  have hseries := (hf.rapid.atTime (Ioo_subset_Icc_self htime)).energy_series (w_bound hh ht)
  exact (sub_pos.mp hj).trans_le (hseries.sum_le_tsum s
    (fun k _ => mul_nonneg (w_nonneg _ _) (sq_nonneg _)))

private def L (p q : Mode) := weight 5 p + weight 5 q + weight 5 (third p q)

private lemma L_ge (p q : Mode) : 1 ≤ L p q := by
  unfold L
  linarith only [one_le_weight 5 p,weight_nonneg 5 q,weight_nonneg 5 (third p q)]

private lemma packet_sob (p q : Mode) (hd : 0 < d) (hd' : d ≤ 1) :
    sob 5 (packet p q d) ≤ 6 * (L p q)^2 := by
  have hu (k : Mode) (hk : weight 5 k ≤ L p q) :
      weight 5 k ^ 2 * ‖packet p q d k‖^2 ≤ (L p q)^2 := by
    have hnorm : ‖packet p q d k‖ ≤ 1 := by
      unfold packet
      split_ifs <;> simp [Complex.norm_real,abs_of_pos hd,hd']
    refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans
      (pow_le_pow_left₀ (weight_nonneg _ _) hk _)
    simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine moment_le (v := fun k => weight 5 k ^ 2) (sq_nonneg _) (fun k => by simp [weight])
    (hu p ?_) (hu q ?_) (hu (third p q) ?_)
  all_goals unfold L
  all_goals linarith only [weight_nonneg 5 p,weight_nonneg 5 q,weight_nonneg 5 (third p q)]

private lemma packet_excess (d : ℝ) (hp : radius p = 1) (hq : 1 < radius q)
    (hr : 1 < radius (third p q)) :
    excess (packet p q d) ≤ 6 * d^2 := by
  have he : excess (packet p q d) = energy (fun k => 1 - (radius k)⁻¹) (packet p q d) := by
    rw [excess,mass,ham,moment,moment,moment,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  obtain ⟨_,aq,ar⟩ := point_values d hp hq hr
  have h (k : Mode) (hk : packet p q d k = (d:ℂ)) :
      (1 - (radius k)⁻¹) * ‖packet p q d k‖^2 ≤ d^2 := by
    rw [hk,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (inv_nonneg.mpr (radius_nonneg _)))
  rw [he]
  exact moment_le (v := fun k => 1 - (radius k)⁻¹) (sq_nonneg _) (fun k => by rw [radius_neg])
    (by simp [hp,sq_nonneg]) (h q aq) (h _ ar)

private lemma packet_basin {N : ℝ} (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1)
    (hp : radius p = 1) (hq : 1 < radius q) (hr : 1 < radius (third p q))
    (hN : 1 ≤ N) (hsmall : 2^24 * (3*m*L p q) ≤ ν * N^β)
    (hδ : N^4 * d^2 ≤ 1) (hmass : mass a ≤ 6)
    (he : ∀ k, ‖a k‖ = ‖packet p q d k‖) :
    InBasin β ν N (3*m*L p q) (scaleField m a) := by
  have hL := L_ge p q
  have hLP := zero_lt_one.trans_le hL
  have hB : 0 < 3*m*L p q := by positivity
  have hbs : m^2 * (6*(L p q)^2) ≤ (3*m*L p q)^2 := by
    linarith only [mul_nonneg (sq_nonneg m) (sq_nonneg (L p q))]
  have hb : m^2 * 6 ≤ (3*m*L p q)^2 :=
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL)) (sq_nonneg _)).trans hbs
  have he' (v : Mode → ℝ) : energy v (scaleField m a) = m^2 * energy v (packet p q d) := by
    rw [energy_scale hm]
    exact congrArg (m^2 * ·) (tsum_congr (fun k => by rw [he]))
  refine ⟨hN,hB,hsmall,?_,?_,?_⟩
  · rw [mass,energy_scale hm]
    exact (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)).trans hb
  · have hs : excess (scaleField m a) = m^2 * excess (packet p q d) := by
      rw [excess,excess,mass,mass,ham,ham,he',he',mul_sub]
    rw [hs]
    calc
      _ ≤ N^4 * (m^2 * (6*d^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (packet_excess d hp hq hr) (sq_nonneg _)) (by positivity)
      _ = m^2 * 6 * (N^4 * d^2) := by ring
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) hδ).trans hb
  · rw [sob,he']
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (packet_sob p q hd hd')
      (sq_nonneg _)).trans hbs) ?_
    have hlt := one_le_pow₀ (n := 3) hN
    exact pow_lt_pow_left₀
      (lt_mul_of_one_lt_left hB (by linarith only [hlt] : 1 < 512*N^3)) hB.le (by decide)

private lemma choose_scale (hb : 0 < β) (hν : 0 < ν) (hm : 0 < m) (p q : Mode) :
    ∃ N : ℝ, 1 ≤ N ∧ 2^24 * (3*m*L p q) ≤ ν * N^β := by
  let B := 3*m*L p q
  let N := max 1 ((2^24 * B / ν)^β⁻¹)
  have hL := zero_lt_one.trans_le (L_ge p q)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨N,le_max_left _ _,?_⟩
  rw [mul_comm ν, ← div_le_iff₀ hν]
  have h : 0 ≤ 2^24 * B / ν := by positivity
  exact (Real.rpow_inv_rpow h hb.ne').symm.le.trans
    (Real.rpow_le_rpow (Real.rpow_nonneg h _) (le_max_right _ _) hb.le)

/-- The two h powers are necessary up to absolute factors for a uniform
initial decrease at fixed h. The examples have smooth global evolution.
Their initial weighted tail can be made arbitrarily small. -/
theorem global_rise {n : ℕ} (hb : 0 < β) (hu : β ≤ 1) (hν : 0 < ν)
    (hh : 0 < h) (ht : h ≤ 1/4) (hn : h * (n:ℝ) = 1)
    (hp : p = (1,0) ∨ p = (0,1)) (hq : q = ((n:ℤ),1)) (hm : 0 < m)
    (hdrive : 2^20 * ν < m * lin β h 3 (if p.2 = 0 then 0 else 1))
    {ε : ℝ} (heps : 0 < ε) :
    ∃ (φ : Point → ℝ) (θ : PhysicalPath), SmoothDatum φ ∧ ClassicalGlobal β ν φ θ ∧
      ‖DSQG.coeff φ p‖ = m ∧ mass (DSQG.coeff φ) ≤ 6*m^2 ∧
      transverse (DSQG.coeff φ) (if p.2 = 0 then 0 else m) ∧
      H h (DSQG.coeff φ) ≤ 384*(m*ε)^2 ∧
      ∀ᶠ t in 𝓝[>] 0, H h (DSQG.coeff φ) < H h (DSQG.coeff (θ t)) := by
  obtain ⟨N,hN,hsmall⟩ := choose_scale hb hν hm p q
  have hn0 := zero_lt_one.trans_le hN
  let d := min ε (N^2)⁻¹
  have hd : 0 < d := lt_min heps (by positivity)
  have hd' : d ≤ 1 := (min_le_right _ _).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hN))
  have hδ : N^4 * d^2 ≤ 1 := by
    have hl : N^2 * d ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg N)).trans_eq
        (mul_inv_cancel₀ (by positivity))
    calc
      _ = (N^2*d)^2 := by ring
      _ ≤ _ := pow_le_one₀ (by positivity) hl
  obtain ⟨a,ha,he,hM,hY,hH,hZ,htf⟩ := sharp_packet hb hu hh ht hn hp hq hd hd'
  have hn' : 4 ≤ (n:ℝ) := by
    linarith only [hn,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]
  have hunit : radius p = 1 := by rcases hp with rfl|rfl <;> norm_num [radius]
  have hy : (n:ℝ) ≤ radius q := by simpa [hq] using abs_fst_le_radius q
  have hz : radius q ≤ 1 + radius (third p q) := by
    have h0 := radius_add_le p (third p q)
    rw [← radius_neg (p + third p q)] at h0
    change radius (third p (third p q)) ≤ _ at h0
    rwa [third_twice,hunit] at h0
  have hy₁ : 1 < radius q := by linarith only [hn',hy]
  have hz₁ : 1 < radius (third p q) := by linarith only [hn',hy,hz]
  let b := scaleField m a
  have hb' : Datum b := ha.scale m
  have hi := packet_basin hm hd hd' hunit hy₁ hz₁ hN hsmall hδ hM he
  obtain ⟨f,hf,-⟩ := global_of_basin hb hu hν hb' hi
  have hprod : ν * Z β h b < transfer h b := by
    have hpos : ν * Z β h a < m * transfer h a := by
      linarith only [mul_lt_mul_of_pos_right hdrive hZ,mul_le_mul_of_nonneg_left htf hm.le]
    have heZ : Z β h b = m^2 * Z β h a := energy_scale hm a _
    rw [heZ,show transfer h b = m^3 * transfer h a from transfer_scale hh ht m ha]
    linarith only [mul_lt_mul_of_pos_left hpos (sq_pos_of_pos hm)]
  have hs (k : Mode) (hk : k ∉ full p q) : b k = 0 := by
    have hz' : a k = 0 := norm_eq_zero.mp (by rw [he]; simp [packet,hk])
    simp [b,scaleField,hz']
  have hg := initial_rise (hf 1 one_pos).1 hh ht (full p q) hs hprod
  refine ⟨scalar b,fun t => scalar (f t),hb'.toSmoothDatum,hf.toClassical hb' hb hu,?_⟩
  rw [hb'.coeff_scalar]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show ‖b p‖ = m * ‖a p‖ from norm_scale hm a p,he,
      (point_values d hunit hy₁ hz₁).1,norm_one,mul_one]
  · rw [show mass b = m^2 * mass a from energy_scale hm a _]
    exact (mul_le_mul_of_nonneg_left hM (sq_nonneg _)).trans_eq (by ring)
  · intro k hk hx
    rw [show ‖b k‖ = m * ‖a k‖ from norm_scale hm a _]
    exact (mul_le_mul_of_nonneg_left (hY k hk hx) hm.le).trans_eq (by split <;> simp)
  · rw [show H h b = m^2 * H h a from energy_scale hm a _]
    have ht' : d^2 ≤ ε^2 := pow_le_pow_left₀ hd.le (min_le_left _ _) 2
    exact (mul_le_mul_of_nonneg_left
      (hH.trans (mul_le_mul_of_nonneg_left ht' (by norm_num))) (sq_nonneg m)).trans_eq (by ring)
  · have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [hg,hw] with t ht' ht''
    simpa only [((hf 1 one_pos).1.datum_at (Ioo_subset_Icc_self ht'')).coeff_scalar] using ht'

/-- At one fixed weight, an arbitrarily large horizontal wave admits
an arbitrarily small tail whose energy initially increases in the
unforced global classical flow. -/
theorem growing_tail (hb : 0 < β) (hu : β ≤ 1) (hν : 0 < ν) (M : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : Point → ℝ) (θ : PhysicalPath), SmoothDatum φ ∧ ClassicalGlobal β ν φ θ ∧
      M < ‖DSQG.coeff φ (1,0)‖ ∧ transverse (DSQG.coeff φ) 0 ∧
      H (1/4) (DSQG.coeff φ) < δ ∧
      ∀ᶠ t in 𝓝[>] 0, H (1/4) (DSQG.coeff φ) < H (1/4) (DSQG.coeff (θ t)) := by
  let m := max (M+1) ((2:ℝ)^24 * ν)
  have hm' : 2^24 * ν ≤ m := le_max_right _ _
  have hm := lt_of_lt_of_le (by positivity : 0 < 2^24 * ν) hm'
  have hM : M < m := (lt_add_one M).trans_le (le_max_left _ _)
  have hh : (0:ℝ) < 1/4 := by norm_num
  have hpow : 1/4 ≤ ((1:ℝ)/4)^β := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh (by norm_num : (1:ℝ)/4 ≤ 1) hu
  have hdrive : 2^20 * ν < m * lin β (1/4) 3 0 := by
    unfold lin
    linarith only [hm',hν,mul_le_mul_of_nonneg_left hpow hm.le]
  let ε := Real.sqrt δ / (32*m)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨φ,θ,hs,hg,hl,-,hy,hH,hr⟩ := global_rise hb hu hν hh le_rfl
    (n:=4) (p:=(1,0)) (q:=(4,1)) (by norm_num) (by simp) (by norm_num) hm
    (by simpa using hdrive) he
  refine ⟨φ,θ,hs,hg,hM.trans_eq hl.symm,by simpa using hy,hH.trans_lt ?_,hr⟩
  have hc : m * ε = Real.sqrt δ / 32 := by unfold ε; field_simp
  rw [hc,div_pow,Real.sq_sqrt hδ.le]
  linarith only [hδ]

end DSQG.Shear.Sharpness
