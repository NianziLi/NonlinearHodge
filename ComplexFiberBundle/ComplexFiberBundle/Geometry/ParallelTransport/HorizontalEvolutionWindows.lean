import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime
import ComplexFiberBundle.Analysis.ODE.SmoothLocalOdeEvolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Local smooth evolution and finite chains in bundle coordinates

Li–Sheng, §3.2, Lemma 3.15. We use a smooth surjection onto the closed
time interval with a continuous section. The open-domain local evolution
theorem can then be used even at a time endpoint. The original ODE recovers
the time derivatives with respect to the original parameter.

A fiber neighborhood is represented by an ambient open set intersected
with the actual fiber. Joint smoothness means continuous mixed partial
derivatives. Each time partial has an extension in the initial coordinates
with jointly continuous spatial Fréchet derivatives of every order.
Restriction to a fixed-base slice gives the partials in fiber coordinates.

The argument applies to arbitrary prescribed coordinate neighborhoods.
This lets us use both the integrable coordinate presentation of §2 and
the real trivialization presentation of prescribed-time lifting. -/
noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace NzLean.HolomorphicConnections

open Definition310 (timeInterval SmoothInChart velocity)

universe u

namespace HorizontalChain

def window (l r : ℝ) : Set ℝ := timeInterval ∩ Ioo l r

private theorem windowUnique (l r : ℝ) : UniqueDiffOn ℝ (window l r) := by
  intro t ht
  exact (uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) t ht.1).inter
    (isOpen_Ioo.mem_nhds ht.2)

private theorem near {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 t, p r) :
    ∃ a b, t ∈ Ioo a b ∧ ∀ r ∈ Ioo a b, p r := by
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp h
  rw [Real.ball_eq_Ioo] at hs
  exact ⟨t - d, t + d, ⟨sub_lt_self _ hd, lt_add_of_pos_right _ hd⟩,
    fun _ hr => hs hr⟩

private theorem nearWithin {t : ℝ} (ht : t ∈ timeInterval) {p : ℝ → Prop}
    (h : ∀ᶠ r in 𝓝[timeInterval] t, p r) :
    ∃ a b, t ∈ window a b ∧ ∀ r ∈ window a b, p r := by
  obtain ⟨a, b, hab, hs⟩ := near (eventually_nhdsWithin_iff.mp h)
  exact ⟨a, b, ⟨ht, hab⟩, fun r hr => hs r hr.2 hr.1⟩

private theorem propagate {D : Set ℝ} (hc : IsPreconnected D) (p : ℝ → Prop)
    (hl : ∀ x ∈ D, ∃ a b, x ∈ Ioo a b ∧
      ∀ y ∈ Ioo a b, y ∈ D → (p x ↔ p y))
    (x : ℝ) (hx : x ∈ D) (hp : p x) : ∀ y ∈ D, p y := by
  let A := {z | z ∈ D → p z}
  let B := {z | z ∈ D → ¬p z}
  have ha (t : ℝ) (ht : t ∈ D) (h : p t) : t ∈ interior A := by
    obtain ⟨a, b, hab, he⟩ := hl t ht
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_Ioo.mem_nhds hab)
        (fun z hz hd => (he z hz hd).mp h))
  have hb (t : ℝ) (ht : t ∈ D) (h : ¬p t) : t ∈ interior B := by
    obtain ⟨a, b, hab, he⟩ := hl t ht
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_Ioo.mem_nhds hab)
        (fun z hz hd hz' => h ((he z hz hd).mpr hz')))
  have hcover : D ⊆ interior A ∪ interior B := by
    intro t ht
    by_cases h : p t
    · exact Or.inl (ha t ht h)
    · exact Or.inr (hb t ht h)
  intro y hy
  by_contra h
  obtain ⟨z, hz, hza, hzb⟩ := hc (interior A) (interior B)
    isOpen_interior isOpen_interior hcover ⟨x, hx, ha x hx hp⟩
    ⟨y, hy, hb y hy h⟩
  exact (show z ∈ D → ¬p z from interior_subset hzb) hz
    ((show z ∈ D → p z from interior_subset hza) hz)

private def tick (r : ℝ) := (Real.sin r + 1) / 2
private def rate (r : ℝ) := Real.cos r / 2
private def back (t : ℝ) := Real.arcsin (2 * t - 1)

private theorem tick_mem (r : ℝ) : tick r ∈ timeInterval := by
  change 0 ≤ (Real.sin r + 1) / 2 ∧ (Real.sin r + 1) / 2 ≤ 1
  constructor <;> linarith [Real.neg_one_le_sin r, Real.sin_le_one r]

private theorem tick_back (t : ℝ) (ht : t ∈ timeInterval) : tick (back t) = t := by
  have h0 : 0 ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  have hl : -1 ≤ 2 * t - 1 := by linarith
  have hr : 2 * t - 1 ≤ 1 := by linarith
  unfold tick back
  rw [Real.sin_arcsin hl hr]
  linarith

private theorem tick_smooth : ContDiff ℝ ∞ tick := by
  unfold tick
  fun_prop

private theorem rate_smooth : ContDiff ℝ ∞ rate := by
  unfold rate
  fun_prop

private theorem tick_deriv (r : ℝ) : HasDerivAt tick (rate r) r := by
  exact ((Real.hasDerivAt_sin r).add_const (1 : ℝ)).div_const 2

private theorem back_cont : Continuous back := by
  unfold back
  exact Real.continuous_arcsin.comp
    (show Continuous (fun t : ℝ => 2 * t - 1) from by fun_prop)

section Evolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def Sol (Ω : Set (ℝ × E)) (F : ℝ × E → E) (I : Set ℝ)
    (z : ℝ → E) : Prop :=
  ∀ t ∈ I, (t, z t) ∈ Ω ∧ HasDerivAt z (F (t, z t)) t

private def Evolution (Ω : Set (ℝ × E)) (F : ℝ × E → E)
    (I : Set ℝ) (V : Set E) (U : ℝ × ℝ × E → E) : Prop :=
  ∀ s ∈ I, ∀ y ∈ V, U (s, s, y) = y ∧
    Sol Ω F I (fun t => U (s, t, y)) ∧
    ∀ z : ℝ → E, z s = y → Sol Ω F I z →
      EqOn z (fun t => U (s, t, y)) I

private theorem derivUnion {f : ℝ → E} {v : E} {x : ℝ} {A B : Set ℝ}
    (ha : HasDerivWithinAt f v A x) (hb : HasDerivWithinAt f v B x) :
    HasDerivWithinAt f v (A ∪ B) x := by
  exact ha.union hb

private theorem join {Ω : Set (ℝ × E)} {F : ℝ × E → E} {I : Set ℝ}
    {a : ℝ} {x y : ℝ → E} (he : x a = y a)
    (hx : Sol Ω F (I ∩ Iic a) x) (hy : Sol Ω F (I ∩ Ici a) y) :
    Sol Ω F I (fun t => if t ≤ a then x t else y t) := by
  let g (t : ℝ) := if t ≤ a then x t else y t
  have el (t : ℝ) (ht : t ≤ a) : g t = x t := ite_eq_left ht
  have er (t : ℝ) (ht : a ≤ t) : g t = y t := by
    rcases lt_or_eq_of_le ht with h | h
    · exact ite_eq_right (not_le.mpr h)
    · subst t
      exact (el a le_rfl).trans he
  have left (t : ℝ) (ht : t ∈ I) (h : t ≤ a) :
      (t, g t) ∈ Ω ∧ HasDerivWithinAt g (F (t, g t)) (Iic a) t := by
    have d := hx t ⟨ht, h⟩
    rw [el t h]
    exact ⟨d.1, d.2.hasDerivWithinAt.congr (fun r hr => el r hr) (el t h)⟩
  have right (t : ℝ) (ht : t ∈ I) (h : a ≤ t) :
      (t, g t) ∈ Ω ∧ HasDerivWithinAt g (F (t, g t)) (Ici a) t := by
    have d := hy t ⟨ht, h⟩
    rw [er t h]
    exact ⟨d.1, d.2.hasDerivWithinAt.congr (fun r hr => er r hr) (er t h)⟩
  intro t ht
  change (t, g t) ∈ Ω ∧ HasDerivAt g (F (t, g t)) t
  rcases lt_trichotomy t a with h | h | h
  · have d := left t ht h.le
    exact ⟨d.1, d.2.hasDerivAt (Iic_mem_nhds h)⟩
  · subst t
    have dl := left a ht le_rfl
    have dr := right a ht le_rfl
    refine ⟨dl.1, (derivUnion dl.2 dr.2).hasDerivAt ?_⟩
    exact mem_of_superset univ_mem (fun r _ => le_total r a)
  · have d := right t ht h.le
    exact ⟨d.1, d.2.hasDerivAt (Ici_mem_nhds h)⟩

private theorem segmentUnique {Ω : Set (ℝ × E)} {F : ℝ × E → E}
    {I : Set ℝ} {V : Set E} {U : ℝ × ℝ × E → E}
    (hbox : I ×ˢ V ⊆ Ω) (ev : Evolution Ω F I V U)
    {w z : ℝ → E} (hw : Sol Ω F I w) {p q : ℝ}
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p ≤ q)
    (hz : ∀ r ∈ Icc p q, z r ∈ V ∧ HasDerivAt z (F (r, z r)) r) :
    z p = w p ↔ z q = w q := by
  have pl : p ∈ Icc p q := ⟨le_rfl, hpq⟩
  have qr : q ∈ Icc p q := ⟨hpq, le_rfl⟩
  have L := ev p hp (z p) (hz p pl).1
  have R := ev q hq (z q) (hz q qr).1
  let y (t : ℝ) := if t ≤ q then z t else U (q, t, z q)
  have sy : Sol Ω F (I ∩ Ici p) y := by
    refine join (a := q) (x := z) (y := fun r => U (q, r, z q)) R.1.symm ?_ ?_
    · intro r hr
      have d := hz r ⟨hr.1.2, hr.2⟩
      exact ⟨hbox ⟨hr.1.1, d.1⟩, d.2⟩
    · intro r hr
      exact R.2.1 r hr.1.1
  let g (t : ℝ) := if t ≤ p then U (p, t, z p) else y t
  have sg : Sol Ω F I g := by
    refine join (a := p) (x := fun r => U (p, r, z p)) (y := y) ?_ ?_ sy
    · change U (p, p, z p) = if p ≤ q then z p else U (q, p, z q)
      rw [ite_eq_left hpq, L.1]
    · intro r hr
      exact L.2.1 r hr.1
  have agree (r : ℝ) (hr : r ∈ Icc p q) : g r = z r := by
    by_cases h : r ≤ p
    · have e := le_antisymm h hr.1
      subst r
      exact (show g p = U (p, p, z p) from ite_eq_left le_rfl).trans L.1
    · change (if r ≤ p then U (p, r, z p) else
        if r ≤ q then z r else U (q, r, z q)) = z r
      rw [ite_eq_right h, ite_eq_left hr.2]
  have unique (r : ℝ) (hr : r ∈ I) (hm : r ∈ Icc p q)
      (he : z r = w r) : EqOn g w I := by
    have u := (ev r hr (z r) (hz r hm).1).2.2
    intro t ht
    exact (u g (agree r hm) sg ht).trans (u w he.symm hw ht).symm
  constructor
  · intro h
    exact (agree q qr).symm.trans (unique p hp pl h hq)
  · intro h
    exact (agree p pl).symm.trans (unique q hq qr h hp)

private theorem shrink {I : Set ℝ} {V : Set E} {U : ℝ × ℝ × E → E}
    (oi : IsOpen I) (ov : IsOpen V) {s : ℝ} {z : E}
    (hs : s ∈ I) (hz : z ∈ V) (hfix : U (s, s, z) = z)
    (hu : ContDiffOn ℝ ∞ U (I ×ˢ I ×ˢ V)) :
    ∃ a b Z, s ∈ Ioo a b ∧ Ioo a b ⊆ I ∧ IsOpen Z ∧ z ∈ Z ∧ Z ⊆ V ∧
      ∀ p ∈ Ioo a b, ∀ q ∈ Ioo a b, ∀ x ∈ Z, U (p, q, x) ∈ V := by
  have hn : I ×ˢ I ×ˢ V ∈ 𝓝 (s, s, z) :=
    (oi.prod (oi.prod ov)).mem_nhds ⟨hs, hs, hz⟩
  have h0 : U (s, s, z) ∈ V := by
    rw [hfix]
    exact hz
  have nh : (I ×ˢ I ×ˢ V) ∩ U ⁻¹' V ∈ 𝓝 (s, s, z) :=
    inter_mem hn ((hu.continuousOn.continuousAt hn) (ov.mem_nhds h0))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp nh
  have inside (p q : ℝ) (x : E) (hp : p ∈ Metric.ball s d)
      (hq : q ∈ Metric.ball s d) (hx : x ∈ Metric.ball z d) :
      (p, q, x) ∈ (I ×ˢ I ×ˢ V) ∩ U ⁻¹' V := by
    apply hball
    change max (dist p s) (max (dist q s) (dist x z)) < d
    exact max_lt_iff.mpr ⟨hp, max_lt_iff.mpr ⟨hq, hx⟩⟩
  obtain ⟨a, b, hab, sub⟩ := near (t := s) (p := fun t => t ∈ Metric.ball s d)
    (Metric.ball_mem_nhds s hd)
  have hss := sub s hab
  have hzz : z ∈ Metric.ball z d := Metric.mem_ball_self hd
  refine ⟨a, b, Metric.ball z d, hab, ?_, Metric.isOpen_ball, hzz, ?_, ?_⟩
  · intro t ht
    exact (inside t s z (sub t ht) hss hzz).1.1
  · intro x hx
    exact (inside s s x hss hss hx).1.2.2
  · intro p hp q hq x hx
    exact (inside p q x (sub p hp) (sub q hq) hx).2

variable {X : Type u} [TopologicalSpace X] [T2Space X]

private theorem track (e : OpenPartialHomeomorph X E)
    {Ω : Set (ℝ × E)} {F : ℝ × E → E} {I : Set ℝ} {V : Set E}
    {U : ℝ × ℝ × E → E} (hbox : I ×ˢ V ⊆ Ω)
    (ev : Evolution Ω F I V U) (ov : IsOpen V) (vt : V ⊆ e.target)
    {a b : ℝ} (sub : Ioo a b ⊆ I) (w : ℝ → E) (hw : Sol Ω F I w)
    (small : ∀ r ∈ Ioo a b, w r ∈ V) (c : ℝ → X) (hc : Continuous c)
    (hd : ∀ r, c r ∈ e.source →
      HasDerivAt (fun t => e (c t)) (F (r, e (c r))) r)
    (s : ℝ) (hs : s ∈ Ioo a b) (he : c s = e.symm (w s)) :
    ∀ t ∈ Ioo a b, c t = e.symm (w t) := by
  refine propagate (D := Ioo a b) isPreconnected_Ioo
    (fun t => c t = e.symm (w t)) ?_ s hs he
  intro t ht
  have wt := vt (small t ht)
  by_cases h : c t = e.symm (w t)
  · have src : c t ∈ e.source := by
      rw [h]
      exact e.map_target wt
    have ec : e (c t) = w t := by rw [h, e.right_inv wt]
    have cv : e (c t) ∈ V := by
      rw [ec]
      exact small t ht
    have cc : ContinuousAt (fun r => e (c r)) t :=
      (e.continuousAt src).comp hc.continuousAt
    have ct : ContinuousAt c t := hc.continuousAt
    have hsrc : ∀ᶠ r in 𝓝 t, c r ∈ e.source :=
      ct (e.open_source.mem_nhds src)
    have hval : ∀ᶠ r in 𝓝 t, e (c r) ∈ V :=
      cc (ov.mem_nhds cv)
    have good : ∀ᶠ r in 𝓝 t, c r ∈ e.source ∧ e (c r) ∈ V :=
      hsrc.and hval
    obtain ⟨l, r, htr, keep⟩ := near good
    refine ⟨l, r, htr, ?_⟩
    intro v hv hvb
    have cmp (p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b)
        (hpl : p ∈ Ioo l r) (hql : q ∈ Ioo l r) (hpq : p ≤ q) :
        e (c p) = w p ↔ e (c q) = w q := by
      refine segmentUnique hbox ev (z := fun t => e (c t)) hw
        (sub hp) (sub hq) hpq ?_
      intro u hu
      have k := keep u ⟨lt_of_lt_of_le hpl.1 hu.1, lt_of_le_of_lt hu.2 hql.2⟩
      exact ⟨k.2, hd u k.1⟩
    have eqv : e (c v) = w v := by
      rcases le_total t v with htv | hvt
      · exact (cmp t v ht hvb htr hv htv).mp ec
      · exact (cmp v t hvb ht hv htr hvt).mpr ec
    exact iff_of_true h (by rw [← eqv, e.left_inv (keep v hv).1])
  · have cw : ContinuousAt (fun r => e.symm (w r)) t :=
      (e.symm.continuousAt wt).comp (hw t (sub ht)).2.continuousAt
    have cp : ContinuousAt (fun r => (c r, e.symm (w r))) t :=
      hc.continuousAt.prodMk cw
    have ne : ∀ᶠ r in 𝓝 t, c r ≠ e.symm (w r) :=
      cp (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (c t, e.symm (w t)) ∈ (Set.diagonal X)ᶜ from h))
    obtain ⟨l, r, htr, keep⟩ := near ne
    exact ⟨l, r, htr, fun v hv _ => iff_of_false h (keep v hv)⟩

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The additional open set O permits the real ODE calculation to be
confined to any chosen complex coordinate neighborhood. -/
private theorem tube [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) (R : E × B → E)
    (hr : ContDiffOn ℝ ∞ R (e.target ×ˢ univ))
    (v : ℝ → B) {l r : ℝ} (hv : ContDiffOn ℝ ∞ v (window l r))
    (u : ℝ) (hu : u ∈ window l r) (x : X) (hx : x ∈ e.source)
    (O : Set X) (ho : IsOpen O) (xo : x ∈ O) :
    ∃ a b Z, back u ∈ Ioo a b ∧ IsOpen Z ∧ e x ∈ Z ∧ Z ⊆ e.target ∧
      ∀ s ∈ Ioo a b, ∃ G : ℝ × E → E,
        ContDiffOn ℝ ∞ G (Ioo a b ×ˢ Z) ∧ MapsTo G (Ioo a b ×ˢ Z) e.target ∧
        (∀ p ∈ Ioo a b ×ˢ Z, e.symm (G p) ∈ O) ∧
        ∀ c : ℝ → X, ContinuousOn c timeInterval →
          (∀ t ∈ timeInterval, c t ∈ e.source →
            HasDerivWithinAt (fun q => e (c q)) (R (e (c t), v t)) timeInterval t) →
          c (tick s) ∈ e.source → e (c (tick s)) ∈ Z →
          ∀ t ∈ Ioo a b, e.symm (G (t, e (c (tick s)))) = c (tick t) := by
  let D := tick ⁻¹' Ioo l r
  let T := e.target ∩ e.symm ⁻¹' O
  let Ω := D ×ˢ T
  let F (p : ℝ × E) := rate p.1 • R (p.2, v (tick p.1))
  have od : IsOpen D := isOpen_Ioo.preimage tick_smooth.continuous
  have ot : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (e.open_target.mem_nhds hz.1)
      ((e.symm.continuousAt hz.1) (ho.mem_nhds hz.2))
  have oo : IsOpen Ω := od.prod ot
  have mt : MapsTo tick D (window l r) := fun t ht => ⟨tick_mem t, ht⟩
  have hvel : ContDiffOn ℝ ∞ (fun p : ℝ × E => v (tick p.1)) Ω :=
    hv.comp (tick_smooth.comp contDiff_fst).contDiffOn (fun _ hp => mt hp.1)
  have hR : ContDiffOn ℝ ∞ (fun p : ℝ × E => R (p.2, v (tick p.1))) Ω :=
    hr.comp (contDiff_snd.contDiffOn.prodMk hvel)
      (fun _ hp => ⟨hp.2.1, mem_univ _⟩)
  have hF : ContDiffOn ℝ ∞ F Ω :=
    (rate_smooth.comp contDiff_fst).contDiffOn.smul hR
  have center : (back u, e x) ∈ Ω := by
    refine ⟨?_, e.map_source hx, ?_⟩
    · change tick (back u) ∈ Ioo l r
      rw [tick_back u hu.1]
      exact hu.2
    · change e.symm (e x) ∈ O
      rw [e.left_inv hx]
      exact xo
  obtain ⟨c, d, V, U, hcd, ov, hvx, box, smooth, flow⟩ :=
    smoothLocalOdeEvolution Ω oo F hF (back u) (e x) center
  have ev : Evolution Ω F (Ioo c d) V U := flow
  have vt' : V ⊆ T := by
    intro z hz
    exact (box (show (back u, z) ∈ Ioo c d ×ˢ V from ⟨hcd, hz⟩)).2
  have vt : V ⊆ e.target := fun _ hz => (vt' hz).1
  obtain ⟨a, b, Z, hab, sub, oz, hzx, zv, small⟩ :=
    shrink isOpen_Ioo ov hcd hvx (ev _ hcd _ hvx).1 smooth
  refine ⟨a, b, Z, hab, oz, hzx, fun _ hz => vt (zv hz), ?_⟩
  intro s hs
  let G (p : ℝ × E) := U (s, p)
  have hG : ContDiffOn ℝ ∞ G (Ioo a b ×ˢ Z) :=
    smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hp => ⟨sub hs, sub hp.1, zv hp.2⟩)
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · intro p hp
    exact vt (small s hs p.1 hp.1 p.2 hp.2)
  · intro p hp
    exact (vt' (small s hs p.1 hp.1 p.2 hp.2)).2
  · intro z hz hdz hz0 hzv
    let C (q : ℝ) := z (tick q)
    have cc : Continuous C := by
      apply continuousOn_univ.mp
      exact hz.comp tick_smooth.continuous.continuousOn (fun q _ => tick_mem q)
    have dc (q : ℝ) (hq : C q ∈ e.source) :
        HasDerivAt (fun t => e (C t)) (F (q, e (C q))) q := by
      have dh := hdz (tick q) (tick_mem q) hq
      have ds := dh.scomp q (tick_deriv q).hasDerivWithinAt
        (show MapsTo tick univ timeInterval from fun t _ => tick_mem t)
      exact ds.hasDerivAt univ_mem
    let y := e (z (tick s))
    have sol := ev s (sub hs) y (zv hzv)
    have start : C s = e.symm (U (s, s, y)) := by
      rw [sol.1]
      exact (e.left_inv hz0).symm
    have eq := track e box ev ov vt sub (fun t => U (s, t, y)) sol.2.1
      (fun t ht => small s hs t ht y hzv) C cc dc s hs start
    exact fun t ht => (eq t ht).symm

end Evolution

section Regularity

variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem iteratesSmooth (l r : ℝ) (p : ℝ → E)
    (hp : ∀ t ∈ window l r, ∀ j : ℕ,
      DifferentiableWithinAt ℝ
        ((fun g : ℝ → E => derivWithin g timeInterval)^[j] p) timeInterval t)
    (j : ℕ) : ContDiffOn ℝ ∞
      ((fun g : ℝ → E => derivWithin g timeInterval)^[j] p) (window l r) := by
  let T (g : ℝ → E) := derivWithin g timeInterval
  let w (i : ℕ) := T^[i] p
  have dif (i : ℕ) : DifferentiableOn ℝ (w i) (window l r) := by
    intro t ht
    exact (hp t ht i).mono inter_subset_left
  have eq (i : ℕ) : EqOn (derivWithin (w i) (window l r))
      (w (i + 1)) (window l r) := by
    intro t ht
    have nxt : w (i + 1) = T (w i) := Function.iterate_succ_apply' T i p
    rw [nxt]
    exact ((hp t ht i).hasDerivWithinAt.mono
      (show window l r ⊆ timeInterval from inter_subset_left)).derivWithin
        (windowUnique l r t ht)
  have reg (k : ℕ) : ∀ i : ℕ, ContDiffOn ℝ k (w i) (window l r) := by
    induction k with
    | zero =>
      intro i
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (dif i).continuousOn
    | succ k ih =>
      intro i
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (windowUnique l r)]
      exact ⟨dif i, by simp, (ih (i + 1)).congr (eq i)⟩
  rw [contDiffOn_infty]
  exact fun k => reg k j

/-- Spatial Fréchet derivatives through order k, jointly continuous in
time and the initial coordinates. -/
def spaceOrder (D : Set ℝ) (Z : Set E) {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : ℝ × E → H) (k : ℕ) : Prop :=
  match k with
  | 0 => ContinuousOn g (D ×ˢ Z)
  | j + 1 => ContinuousOn g (D ×ˢ Z) ∧
      ∃ d : ℝ × E → E →L[ℝ] H,
        (∀ t ∈ D, ∀ y ∈ Z, HasFDerivAt (fun z => g (t, z)) (d (t, y)) y) ∧
          spaceOrder D Z d j
termination_by structural k

/-- The kth time partial, taken within the original time domain, admits
an extension in the initial coordinates with all spatial derivatives. -/
def timeOrder {X : Type u} (D : Set ℝ) (Z : Set E) (C : Set X) (e : X → E)
    (q : ℝ → X → E) (k : ℕ) : Prop :=
  match k with
  | 0 => ∃ g : ℝ × E → E, (∀ j : ℕ, spaceOrder D Z g j) ∧
      (∀ t ∈ D, ContDiffOn ℝ ∞ (fun y => g (t, y)) Z) ∧
      ∀ y ∈ C, ∀ t ∈ D, q t y = g (t, e y)
  | j + 1 => ∃ d : ℝ → X → E,
      (∀ y ∈ C, ∀ t ∈ D, HasDerivWithinAt (fun r => q r y) (d t y) D t) ∧
        timeOrder D Z C e d j

private theorem jacSmooth {W : Set E} (ho : IsOpen W) {g : E → F}
    (hg : ContDiffOn ℝ ∞ g W) : ContDiffOn ℝ ∞ (fderiv ℝ g) W := by
  exact hg.fderiv_of_isOpen ho (by simp)

private theorem diffSmooth {D : Set ℝ} (hd : UniqueDiffOn ℝ D)
    {g : ℝ → F} (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (derivWithin g D) D := by
  exact hg.derivWithin hd (by simp)

private theorem spatialSmooth {D : Set ℝ} {W : Set B} {Z : Set E}
    (ow : IsOpen W) (oz : IsOpen Z) (φ : ℝ → B)
    (hc : ContinuousOn φ D) (hm : MapsTo φ D W) (k : ℕ) :
    ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (G : B × E → H),
      ContDiffOn ℝ ∞ G (W ×ˢ Z) →
      spaceOrder D Z (fun p => G (φ p.1, p.2)) k := by
  have cf : ContinuousOn (fun p : ℝ × E => φ p.1) (D ×ˢ Z) :=
    hc.comp (show ContinuousOn (Prod.fst : ℝ × E → ℝ) (D ×ˢ Z)
      from continuous_fst.continuousOn) (fun _ hp => hp.1)
  have cp : ContinuousOn (fun p : ℝ × E => (φ p.1, p.2)) (D ×ˢ Z) :=
    cf.prodMk continuous_snd.continuousOn
  have mp : MapsTo (fun p : ℝ × E => (φ p.1, p.2)) (D ×ˢ Z) (W ×ˢ Z) :=
    fun _ hp => ⟨hm hp.1, hp.2⟩
  induction k with
  | zero =>
    intro H H1 H2 G hg
    exact hg.continuousOn.comp cp mp
  | succ k ih =>
    intro H H1 H2 G hg
    let L : E →L[ℝ] B × E := ContinuousLinearMap.inr ℝ B E
    let G' (p : B × E) := (fderiv ℝ G p).comp L
    have hG' : ContDiffOn ℝ ∞ G' (W ×ˢ Z) :=
      (jacSmooth (ow.prod oz) hg).clm_comp
        (show ContDiffOn ℝ ∞ (fun _ : B × E => L) (W ×ˢ Z) from contDiffOn_const)
    refine ⟨hg.continuousOn.comp cp mp, fun p => G' (φ p.1, p.2), ?_, ih G' hG'⟩
    intro t ht y hy
    have hy' : HasFDerivAt (fun z : E => (φ t, z)) L y := by
      have he : (fun z : E => (φ t, z)) = fun z => (φ t, (0 : E)) + L z := by
        funext z
        change (φ t, z) = (φ t + 0, (0 : E) + z)
        rw [add_zero, zero_add]
      rw [he]
      exact L.hasFDerivAt.const_add _
    have hG := hg.contDiffAt ((ow.prod oz).mem_nhds
      (show (φ t, y) ∈ W ×ˢ Z from ⟨hm ht, hy⟩))
    exact (hG.differentiableAt (by simp)).hasFDerivAt.comp y hy'

private theorem nextSmooth {T : Set E} (ot : IsOpen T)
    (R : E × B → E) (hr : ContDiffOn ℝ ∞ R (T ×ˢ univ))
    (H : E × F → E) (hh : ContDiffOn ℝ ∞ H (T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : E × F × B × F =>
      fderiv ℝ H (p.1, p.2.1) (R (p.1, p.2.2.1), p.2.2.2)) (T ×ˢ univ) := by
  let D := T ×ˢ (univ : Set (F × B × F))
  have a : ContDiff ℝ ∞ (fun p : E × F × B × F => (p.1, p.2.1)) := by fun_prop
  have b : ContDiff ℝ ∞ (fun p : E × F × B × F => (p.1, p.2.2.1)) := by fun_prop
  have c : ContDiff ℝ ∞ (fun p : E × F × B × F => p.2.2.2) := by fun_prop
  have hj : ContDiffOn ℝ ∞ (fun p => fderiv ℝ H (p.1, p.2.1)) D :=
    (jacSmooth (ot.prod isOpen_univ) hh).comp a.contDiffOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hR : ContDiffOn ℝ ∞ (fun p => R (p.1, p.2.2.1)) D :=
    hr.comp b.contDiffOn (fun _ hp => ⟨hp.1, mem_univ _⟩)
  exact hj.clm_apply (hR.prodMk c.contDiffOn)

private theorem allOrders {X : Type u} {D : Set ℝ} {T Z : Set E} {W : Set ℝ}
    (hd : UniqueDiffOn ℝ D) (ot : IsOpen T) (ow : IsOpen W) (oz : IsOpen Z)
    (mb : MapsTo back D W) (G : ℝ × E → E)
    (hg : ContDiffOn ℝ ∞ G (W ×ˢ Z)) (mg : MapsTo G (W ×ˢ Z) T)
    (C : Set X) (e : X → E) (me : MapsTo e C Z)
    (z : ℝ → X → E) (hz : ∀ y ∈ C, ∀ t ∈ D, z t y = G (back t, e y))
    (R : E × B → E) (hr : ContDiffOn ℝ ∞ R (T ×ˢ univ))
    (v : ℝ → B) (hv : ContDiffOn ℝ ∞ v D)
    (dz : ∀ y ∈ C, ∀ t ∈ D,
      HasDerivWithinAt (fun r => z r y) (R (z t y, v t)) D t)
    (k : ℕ) : timeOrder D Z C e z k := by
  suffices general : ∀ j : ℕ,
      ∀ {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
        (p : ℝ → L) (H : E × L → E),
        ContDiffOn ℝ ∞ p D → ContDiffOn ℝ ∞ H (T ×ˢ univ) →
        timeOrder D Z C e (fun t y => H (z t y, p t)) j by
    exact general k v Prod.fst hv contDiff_fst.contDiffOn
  intro j
  induction j with
  | zero =>
    intro L L1 L2 p H hp hH
    let A := W ×ˢ (univ : Set L)
    let φ (t : ℝ) := (back t, p t)
    let K (q : (ℝ × L) × E) := H (G (q.1.1, q.2), q.1.2)
    have hφ : ContinuousOn φ D := back_cont.continuousOn.prodMk hp.continuousOn
    have mφ : MapsTo φ D A := fun _ ht => ⟨mb ht, mem_univ _⟩
    have f1 : ContDiff ℝ ∞ (fun q : (ℝ × L) × E => (q.1.1, q.2)) := by fun_prop
    have f2 : ContDiff ℝ ∞ (fun q : (ℝ × L) × E => q.1.2) := by fun_prop
    have g1 : ContDiffOn ℝ ∞ (fun q => G (q.1.1, q.2)) (A ×ˢ Z) :=
      hg.comp f1.contDiffOn (fun _ hq => ⟨hq.1.1, hq.2⟩)
    have hK : ContDiffOn ℝ ∞ K (A ×ˢ Z) :=
      hH.comp (g1.prodMk f2.contDiffOn)
        (fun _ hq => ⟨mg ⟨hq.1.1, hq.2⟩, mem_univ _⟩)
    refine ⟨fun q => K (φ q.1, q.2),
      fun n => spatialSmooth (ow.prod isOpen_univ) oz φ hφ mφ n K hK, ?_, ?_⟩
    · intro t ht
      have hj : ContDiffOn ℝ ∞ (fun x : E => (φ t, x)) Z :=
        contDiffOn_const.prodMk contDiffOn_id
      exact hK.comp hj (fun _ hx => ⟨mφ ht, hx⟩)
    · intro y hy t ht
      change H (z t y, p t) = H (G (back t, e y), p t)
      rw [hz y hy t ht]
  | succ j ih =>
    intro L L1 L2 p H hp hH
    let p' (t : ℝ) := (p t, v t, derivWithin p D t)
    let H' (q : E × L × B × L) :=
      fderiv ℝ H (q.1, q.2.1) (R (q.1, q.2.2.1), q.2.2.2)
    have hp' : ContDiffOn ℝ ∞ p' D :=
      hp.prodMk (hv.prodMk (diffSmooth hd hp))
    have hH' : ContDiffOn ℝ ∞ H' (T ×ˢ univ) := nextSmooth ot R hr H hH
    refine ⟨fun t y => H' (z t y, p' t), ?_, ih p' H' hp' hH'⟩
    intro y hy t ht
    have zt : z t y ∈ T := by
      rw [hz y hy t ht]
      exact mg ⟨mb ht, me hy⟩
    have hAt := hH.contDiffAt ((ot.prod isOpen_univ).mem_nhds
      (show (z t y, p t) ∈ T ×ˢ (univ : Set L) from ⟨zt, mem_univ _⟩))
    have dp := ((hp t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    exact (hAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t
      ((dz y hy t ht).prodMk dp)

end Regularity

section Coordinates
variable {ι X S : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
  {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The coordinate data used by the horizontal ODE. For (1,0) splittings
the right hand side is the sum of the lift and its conjugate. -/
structure System (ι : Type u) (B E : Type)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → S) where
  base : ι → OpenPartialHomeomorph S B
  chart : ι → OpenPartialHomeomorph X E
  covers : ∀ x, ∃ i, x ∈ (chart i).source
  liesOver : ∀ i x, x ∈ (chart i).source → f x ∈ (base i).source
  response : ι → E × B → E
  smooth : ∀ i, ContDiffOn ℝ ∞ (response i) ((chart i).target ×ˢ univ)

variable {f : X → S}

def SmoothPath (A : System ι B E f) (γ : ℝ → S) : Prop :=
  ContinuousOn γ timeInterval ∧ ∀ i, ∀ t ∈ timeInterval, γ t ∈ (A.base i).source →
    SmoothInChart (fun r => A.base i (γ r)) t

def SmoothLift (A : System ι B E f) (c : ℝ → X) : Prop :=
  ContinuousOn c timeInterval ∧ ∀ t ∈ timeInterval, ∀ i, c t ∈ (A.chart i).source →
    SmoothInChart (fun r => A.chart i (c r)) t

def Horizontal (A : System ι B E f) (γ : ℝ → S) (D : Set ℝ) (c : ℝ → X) : Prop :=
  ContinuousOn c D ∧ ∀ t ∈ D, f (c t) = γ t ∧
    ∀ i, c t ∈ (A.chart i).source →
      HasDerivWithinAt (fun r => A.chart i (c r))
        (A.response i (A.chart i (c t), velocity (fun r => A.base i (γ r)) t)) D t

/-- Completeness asks only for lifts starting at time zero. -/
def Complete (A : System ι B E f) : Prop :=
  ∀ γ, SmoothPath A γ → ∀ x, f x = γ 0 →
    ∃ c, c 0 = x ∧ SmoothLift A c ∧ Horizontal A γ timeInterval c

def PrescribedTime (A : System ι B E f) (γ : ℝ → S) : Prop :=
  ∀ s ∈ timeInterval, ∀ x, f x = γ s →
    ∃ c, c s = x ∧ SmoothLift A c ∧ Horizontal A γ timeInterval c

def Homogeneous (A : System ι B E f) : Prop :=
  ∀ i, ∀ z ∈ (A.chart i).target, ∀ (k : ℝ) (v : B),
    A.response i (z, k • v) = k • A.response i (z, v)

omit [T2Space X] [FiniteDimensional ℝ E] in
private theorem speedSmooth {A : System ι B E f} {γ : ℝ → S}
    (hg : SmoothPath A γ) (i : ι)
    {l r : ℝ} (hs : ∀ t ∈ window l r, γ t ∈ (A.base i).source) :
    ContDiffOn ℝ ∞ (velocity (fun t => A.base i (γ t))) (window l r) := by
  exact iteratesSmooth l r (fun q => A.base i (γ q))
    (fun t ht j => hg.2 i t ht.1 (hs t ht) j) 1

variable {A : System ι B E f} {γ : ℝ → S}

/-- Uniqueness from an arbitrary time including both endpoints. -/
theorem uniqueLift (hg : SmoothPath A γ) {c d : ℝ → X}
    (hc : Horizontal A γ timeInterval c) (hd : Horizontal A γ timeInterval d)
    (s : ℝ) (hs : s ∈ timeInterval) (he : c s = d s) :
    Set.EqOn c d timeInterval := by
  have eq : ∀ y ∈ timeInterval, c y = d y := by
    refine propagate (D := timeInterval) isPreconnected_Icc (fun t => c t = d t)
      ?_ s hs he
    intro u hu
    by_cases h : c u = d u
    · obtain ⟨i, hi⟩ := A.covers (c u)
      have hb := A.liesOver i _ hi
      rw [(hc.2 u hu).1] at hb
      have eb : ∀ᶠ t in 𝓝[timeInterval] u, γ t ∈ (A.base i).source :=
        (hg.1 u hu) ((A.base i).open_source.mem_nhds hb)
      obtain ⟨p, q, hup, sub⟩ := nearWithin hu eb
      obtain ⟨a, b, Z, hab, _, hz, _, maps⟩ :=
        tube (A.chart i) (A.response i) (A.smooth i)
          _ (speedSmooth hg i sub) u hup (c u) hi univ isOpen_univ (mem_univ _)
      obtain ⟨G, _, _, _, cmp⟩ := maps (back u) hab
      have hu' : c (tick (back u)) = d (tick (back u)) := by
        rw [tick_back u hu, h]
      have src : c (tick (back u)) ∈ (A.chart i).source := by rw [tick_back u hu]; exact hi
      have inz : A.chart i (c (tick (back u))) ∈ Z := by rw [tick_back u hu]; exact hz
      have ev : ∀ᶠ t in 𝓝 u, back t ∈ Ioo a b :=
        back_cont.continuousAt (isOpen_Ioo.mem_nhds hab)
      obtain ⟨l,r,hul,keep⟩ := near ev
      refine ⟨l,r,hul,fun y hy hy' => iff_of_true h ?_⟩
      have c1 := cmp c hc.1 (fun t ht => (hc.2 t ht).2 i) src inz _ (keep y hy)
      have d1 := cmp d hd.1 (fun t ht => (hd.2 t ht).2 i)
        (hu' ▸ src) (hu' ▸ inz) _ (keep y hy)
      rw [tick_back y hy', hu'] at c1
      rw [tick_back y hy'] at d1
      exact c1.symm.trans d1
    · have ev : ∀ᶠ t in 𝓝[timeInterval] u, c t ≠ d t :=
        by
          obtain ⟨U,V,ou,ov,cu,dv,dis⟩ := t2_separation h
          filter_upwards [(hc.1 u hu) (ou.mem_nhds cu), (hd.1 u hu) (ov.mem_nhds dv)]
            with t ht kt heq
          exact disjoint_left.mp dis ht (show c t ∈ V from heq.symm ▸ kt)
      obtain ⟨l,r,hul,keep⟩ := nearWithin hu ev
      exact ⟨l,r,hul.2,fun y hy hy' => iff_of_false h (keep y ⟨hy',hy⟩)⟩
  exact fun {y} hy => eq y hy

private theorem memZero : (0 : ℝ) ∈ timeInterval :=
  ⟨le_rfl, zero_le_one⟩

private theorem memOne : (1 : ℝ) ∈ timeInterval :=
  ⟨zero_le_one, le_rfl⟩

private theorem convexTime : Convex ℝ timeInterval := convex_Icc 0 1

private theorem uniqueDiffTime : UniqueDiffOn ℝ timeInterval :=
  uniqueDiffOn_Icc zero_lt_one

private def seg (a b t : ℝ) : ℝ := a + t * (b - a)

private theorem seg_zero (a b : ℝ) : seg a b 0 = a := by
  simp [seg]

private theorem seg_one (a b : ℝ) : seg a b 1 = b := by
  unfold seg
  ring

private theorem seg_deriv (a b t : ℝ) : HasDerivAt (seg a b) (b - a) t := by
  change HasDerivAt (fun r : ℝ => a + r * (b - a)) (b - a) t
  simpa using (((hasDerivAt_id t).mul_const (b - a)).const_add a)

private theorem seg_cont (a b : ℝ) : Continuous (seg a b) :=
  continuous_iff_continuousAt.mpr fun t => (seg_deriv a b t).continuousAt

private theorem seg_maps {J : Set ℝ} {a b : ℝ}
    (hJ : Convex ℝ J) (ha : a ∈ J) (hb : b ∈ J) :
    MapsTo (seg a b) timeInterval J := by
  intro t ht
  have e : seg a b t = (1 - t) • a + t • b := by
    simp only [seg, smul_eq_mul]
    ring
  rw [e]
  exact hJ ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Iterated within derivatives of an affine pullback acquire successive
powers of the slope. This includes negative and zero slopes. -/
private theorem smooth_affine {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {p : ℝ → F} {D : Set ℝ}
    (hm : MapsTo (seg a b) timeInterval timeInterval)
    (hs : D ⊆ timeInterval)
    (ho : ∀ t ∈ D, D ∈ 𝓝[timeInterval] t)
    (hp : ∀ t ∈ D, SmoothInChart p (seg a b t)) :
    ∀ t ∈ D, SmoothInChart (p ∘ seg a b) t := by
  let v := velocity (F := F)
  let g := seg a b
  let d := b - a
  have step (k : ℕ)
      (hk : EqOn (v^[k] (p ∘ g))
        (fun r => d ^ k • (v^[k] p) (g r)) D)
      (t : ℝ) (ht : t ∈ D) :
      HasDerivWithinAt (v^[k] (p ∘ g))
        (d ^ (k + 1) • (v^[k + 1] p) (g t)) timeInterval t := by
    have h : HasDerivWithinAt (v^[k] p)
        (v (v^[k] p) (g t)) timeInterval (g t) :=
      (hp t ht k).hasDerivWithinAt
    have h' : HasDerivWithinAt ((v^[k] p) ∘ g)
        (d • v (v^[k] p) (g t)) timeInterval t :=
      h.scomp t (seg_deriv a b t).hasDerivWithinAt hm
    have he : (v^[k] (p ∘ g)) =ᶠ[𝓝[timeInterval] t]
        (fun r => d ^ k • ((v^[k] p) ∘ g) r) := by
      filter_upwards [ho t ht] with r hr
      exact hk hr
    rw [Function.iterate_succ_apply', pow_succ, mul_smul]
    exact (h'.const_smul (d ^ k)).congr_of_eventuallyEq he (hk ht)
  have iter (k : ℕ) : EqOn (v^[k] (p ∘ g))
      (fun r => d ^ k • (v^[k] p) (g r)) D := by
    induction k with
    | zero =>
      intro t ht
      change p (g t) = d ^ 0 • p (g t)
      rw [pow_zero, one_smul]
    | succ k ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      exact (step k ih t ht).derivWithin (uniqueDiffTime t (hs ht))
  intro t ht k
  exact (step k (iter k) t ht).differentiableWithinAt

omit [T2Space X] [FiniteDimensional ℝ E] in
private theorem base_segment {a b : ℝ} (hg : SmoothPath A γ)
    (hm : MapsTo (seg a b) timeInterval timeInterval) :
    SmoothPath A (γ ∘ seg a b) := by
  have hc : ContinuousOn (γ ∘ seg a b) timeInterval :=
    hg.1.comp (seg_cont a b).continuousOn hm
  refine ⟨hc, ?_⟩
  intro s
  let e := A.base s
  let D : Set ℝ := timeInterval ∩ (γ ∘ seg a b) ⁻¹' e.source
  have hD : ∀ t ∈ D, D ∈ 𝓝[timeInterval] t := by
    intro t ht
    have hmem : (γ ∘ seg a b) t ∈ e.source := ht.2
    exact inter_mem self_mem_nhdsWithin (hc t ht.1 (e.open_source.mem_nhds hmem))
  have hp : ∀ t ∈ D, SmoothInChart (fun r => e (γ r)) (seg a b t) := by
    intro t ht
    exact hg.2 s _ (hm ht.1) ht.2
  intro t ht hmem
  exact smooth_affine (p := fun r => e (γ r)) (D := D)
    hm (fun _ h => h.1) hD hp t ⟨ht, hmem⟩

omit [T2Space X] [FiniteDimensional ℝ E] in
private theorem lift_segment {a b : ℝ} {J : Set ℝ} {c : ℝ → X}
    (lin : Homogeneous A) (hg : SmoothPath A γ) (hJ : J ⊆ timeInterval)
    (hm : MapsTo (seg a b) timeInterval J) (hc : Horizontal A γ J c) :
    Horizontal A (γ ∘ seg a b) timeInterval (c ∘ seg a b) := by
  have hm' : MapsTo (seg a b) timeInterval timeInterval :=
    fun _ ht => hJ (hm ht)
  refine ⟨hc.1.comp (seg_cont a b).continuousOn hm, ?_⟩
  intro t ht
  have ht' := hm ht
  have hl := hc.2 (seg a b t) ht'
  refine ⟨hl.1, ?_⟩
  intro i hi
  have hb : γ (seg a b t) ∈ (A.base i).source := by
    rw [← hl.1]
    exact A.liesOver i _ hi
  let p : ℝ → B := fun r => A.base i (γ r)
  have hp : DifferentiableWithinAt ℝ p timeInterval (seg a b t) :=
    hg.2 i _ (hJ ht') hb 0
  have hv : velocity (p ∘ seg a b) t = (b - a) • velocity p (seg a b t) :=
    (hp.hasDerivWithinAt.scomp t (seg_deriv a b t).hasDerivWithinAt hm').derivWithin
      (uniqueDiffTime t ht)
  change HasDerivWithinAt ((fun r => A.chart i (c r)) ∘ seg a b)
    (A.response i (A.chart i (c (seg a b t)), velocity (p ∘ seg a b) t)) timeInterval t
  rw [hv, lin i (A.chart i (c (seg a b t))) ((A.chart i).map_source hi)]
  exact (hl.2 i hi).scomp t (seg_deriv a b t).hasDerivWithinAt hm

/-- Reverse the initial segment, lift that reversed path, and use
uniqueness at its final time to identify the prescribed value. -/
theorem prescribedTime (lin : Homogeneous A) (hcomplete : Complete A)
    (hg : SmoothPath A γ) : PrescribedTime A γ := by
  intro a ha x hx
  have hm := seg_maps convexTime ha memZero
  have hg' := base_segment hg hm
  have hx' : f x = (γ ∘ seg a 0) 0 := by
    simpa only [Function.comp_apply, seg_zero] using hx
  obtain ⟨k, hk0, _, hk⟩ := hcomplete (γ ∘ seg a 0) hg' x hx'
  have hk1 : f (k 1) = γ 0 := by
    simpa only [Function.comp_apply, seg_one] using (hk.2 1 memOne).1
  obtain ⟨c, hc0, hsc, hc⟩ := hcomplete γ hg (k 1) hk1
  have hc' := lift_segment lin hg (J := timeInterval) Subset.rfl hm hc
  have he : k 1 = (c ∘ seg a 0) 1 := by
    simpa only [Function.comp_apply, seg_one] using hc0.symm
  have hagree := uniqueLift hg' hk hc' 1 memOne he
  have hfirst : k 0 = c a := by
    simpa only [Function.comp_apply, seg_zero] using hagree memZero
  exact ⟨c, hfirst.symm.trans hk0, hsc, hc⟩

omit [T2Space X] [FiniteDimensional ℝ E] in
private theorem restrictHorizontal {A : System ι B E f} {γ : ℝ → S}
    {D : Set ℝ} {c d : ℝ → X} (hc : Horizontal A γ timeInterval c)
    (sub : D ⊆ timeInterval) (he : EqOn d c D) : Horizontal A γ D d := by
  refine ⟨(hc.1.mono sub).congr he, ?_⟩
  intro t ht
  have h := hc.2 t (sub ht)
  refine ⟨by rw [he ht]; exact h.1, ?_⟩
  intro i hi
  rw [he ht] at hi ⊢
  exact ((h.2 i hi).mono sub).congr
    (fun r hr => congrArg (A.chart i) (he hr)) (congrArg (A.chart i) (he ht))

/-- The relatively open neighborhood represented by V in the fiber over γ s. -/
def portion (f : X → S) (γ : ℝ → S) (s : ℝ) (V : Set X) : Set X :=
  V ∩ {y | f y = γ s}

/-- One evolution, with image in a single chart and a prescribed open set.
The mixed partials use the same chart for the whole window. -/
def Leg (U : Set X → Prop) (A : System ι B E f) (γ : ℝ → S) (h : ℝ → X)
    (s t : ℝ) (V W : Set X) : Prop :=
  IsOpen V ∧ h s ∈ portion f γ s V ∧
    ∃ (l r : ℝ) (i : ι) (O : Set X)
      (Z : Set E) (Q : ℝ → X → X),
      s ∈ window l r ∧ t ∈ window l r ∧ IsOpen O ∧ U O ∧
      IsOpen Z ∧ Z ⊆ (A.chart i).target ∧
      (∀ y ∈ portion f γ s V,
        y ∈ (A.chart i).source ∧ A.chart i y ∈ Z ∧ Q s y = y ∧
        Horizontal A γ (window l r) (fun u => Q u y) ∧
        ContDiffOn ℝ ∞ (fun u => A.chart i (Q u y)) (window l r) ∧
        Q t y ∈ portion f γ t W ∧
        ∀ u ∈ window l r, Q u y ∈ (A.chart i).source ∧ Q u y ∈ O) ∧
      (∀ u ∈ window l r, Q u (h s) = h u) ∧
      ∀ k : ℕ, timeOrder (window l r) Z (portion f γ s V) (A.chart i)
        (fun u y => A.chart i (Q u y)) k

/-- The last ambient neighborhood is auxiliary. Choosing it to be the
whole space leaves precisely the requested successive inclusions. -/
def Chain (U : Set X → Prop) (A : System ι B E f) (γ : ℝ → S) (h : ℝ → X) (a b : ℝ) : Prop :=
  ∃ (N : ℕ) (s : ℕ → ℝ) (V : ℕ → Set X),
    1 ≤ N ∧ (a = b → N = 1) ∧ s 0 = a ∧ s N = b ∧
    (a ≤ b → Monotone s) ∧ (b ≤ a → Antitone s) ∧
    ∀ i : ℕ, i < N → Leg U A γ h (s i) (s (i + 1)) (V i) (V (i + 1))

def CanStep (U : Set X → Prop) (A : System ι B E f) (γ : ℝ → S) (h : ℝ → X)
    (s t : ℝ) : Prop :=
  ∀ W : Set X, IsOpen W → h t ∈ W → ∃ V, Leg U A γ h s t V W

/-- The ODE domain is restricted to the prescribed open set before
applying local evolution. The inverse image of the next neighborhood
performs the backward shrinking of the initial neighborhood. -/
theorem localLegs (U : Set X → Prop) (A : System ι B E f) (γ : ℝ → S)
    (ha : PrescribedTime A γ) (hg : SmoothPath A γ) (h : ℝ → X)
    (hh : Horizontal A γ timeInterval h)
    (u : ℝ) (hu : u ∈ timeInterval)
    (charts : ∃ O, IsOpen O ∧ h u ∈ O ∧ U O) :
    ∃ l r, u ∈ window l r ∧ ∀ s ∈ window l r, ∀ t ∈ window l r,
      CanStep U A γ h s t := by
  obtain ⟨O, oo, ho, had⟩ := charts
  obtain ⟨i, hi⟩ := A.covers (h u)
  let e := A.chart i
  have hb : γ u ∈ (A.base i).source := by
    rw [← (hh.2 u hu).1]
    exact A.liesOver i _ hi
  have eb : ∀ᶠ t in 𝓝[timeInterval] u, γ t ∈ (A.base i).source :=
    (hg.1 u hu) ((A.base i).open_source.mem_nhds hb)
  obtain ⟨c, d, huc, subc⟩ := nearWithin hu eb
  let v := velocity (fun t => A.base i (γ t))
  let R := A.response i
  have hv : ContDiffOn ℝ ∞ v (window c d) := speedSmooth hg i subc
  have hr : ContDiffOn ℝ ∞ R (e.target ×ˢ univ) := A.smooth i
  obtain ⟨a, b, Z, hab, oz, hz, zt, maps⟩ :=
    tube e R hr v hv u huc (h u) hi O oo ho
  let V₀ := e.source ∩ e ⁻¹' Z
  have ov : IsOpen V₀ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (e.open_source.mem_nhds hx.1)
      ((e.continuousAt hx.1) (oz.mem_nhds hx.2))
  have hv₀ : h u ∈ V₀ := ⟨hi, hz⟩
  have around : ∀ᶠ t in 𝓝[timeInterval] u,
      t ∈ Ioo c d ∧ back t ∈ Ioo a b ∧ h t ∈ V₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds huc.2))
      (inter_mem (mem_nhdsWithin_of_mem_nhds
        (back_cont.continuousAt (isOpen_Ioo.mem_nhds hab)))
        ((hh.1 u hu) (ov.mem_nhds hv₀)))
  obtain ⟨l, r, hul, keep⟩ := nearWithin hu around
  let D := window l r
  have sub : D ⊆ window c d := fun t ht => ⟨ht.1, (keep t ht).1⟩
  have mb : MapsTo back D (Ioo a b) := fun t ht => (keep t ht).2.1
  refine ⟨l, r, hul, ?_⟩
  intro s hs t ht W ow hw
  obtain ⟨G, hG, mG, inside, cmp⟩ := maps (back s) (mb hs)
  let Q (q : ℝ) (y : X) := e.symm (G (back q, e y))
  have same (z : ℝ → X) (hz' : Horizontal A γ timeInterval z)
      (hzs : z s ∈ V₀) (q : ℝ) (hq : q ∈ D) : Q q (z s) = z q := by
    have src : z (tick (back s)) ∈ V₀ := by
      rw [tick_back s hs.1]
      exact hzs
    have he := cmp z hz'.1 (fun w hw' hs' => (hz'.2 w hw').2 i hs')
      src.1 src.2 (back q) (mb hq)
    rw [tick_back s hs.1, tick_back q hq.1] at he
    exact he
  have hhs : h s ∈ V₀ := (keep s hs).2.2
  have refpath : ∀ q ∈ D, Q q (h s) = h q := same h hh hhs
  have inChart (y : X) (hy : y ∈ V₀) (q : ℝ) (hq : q ∈ D) :
      Q q y ∈ e.source ∧ e (Q q y) = G (back q, e y) := by
    have m : G (back q, e y) ∈ e.target := mG ⟨mb hq, hy.2⟩
    exact ⟨e.map_target m, e.right_inv m⟩
  have inAdapted (y : X) (hy : y ∈ V₀) (q : ℝ) (hq : q ∈ D) :
      Q q y ∈ O := inside (back q, e y) ⟨mb hq, hy.2⟩
  have hin : (back t, e (h s)) ∈ Ioo a b ×ˢ Z := ⟨mb ht, hhs.2⟩
  have hec : ContinuousAt (fun y => (back t, e y)) (h s) :=
    continuousAt_const.prodMk (e.continuousAt hhs.1)
  let V := interior (V₀ ∩ Q t ⁻¹' W)
  have hm : h s ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    have hq : Q t (h s) ∈ W := by
      rw [refpath t ht]
      exact hw
    have nv : e.symm ⁻¹' W ∈ 𝓝 (G (back t, e (h s))) :=
      (e.symm.continuousAt (mG hin)) (ow.mem_nhds hq)
    have nw : G ⁻¹' (e.symm ⁻¹' W) ∈ 𝓝 (back t, e (h s)) :=
      (hG.continuousOn.continuousAt ((isOpen_Ioo.prod oz).mem_nhds hin)) nv
    exact inter_mem (ov.mem_nhds hhs) (hec nw)
  let C := portion f γ s V
  have cy (y : X) (hy : y ∈ C) : y ∈ V₀ ∩ Q t ⁻¹' W := interior_subset hy.1
  have hor (y : X) (hy : y ∈ C) :
      Q s y = y ∧ Horizontal A γ D (fun q => Q q y) ∧
        ContDiffOn ℝ ∞ (fun q => e (Q q y)) D := by
    obtain ⟨z, he, hsz, hc⟩ :=
      ha s hs.1 y hy.2
    have mz : z s ∈ V₀ := by
      rw [he]
      exact (cy y hy).1
    have rel : EqOn (fun q => Q q y) z D := by
      intro q hq
      have eq := same z hc mz q hq
      rw [he] at eq
      exact eq
    have smoothz : ContDiffOn ℝ ∞ (fun q => e (z q)) D := by
      refine iteratesSmooth l r (fun q => e (z q)) ?_ 0
      intro q hq k
      have src : z q ∈ e.source := by
        rw [← rel hq]
        exact (inChart y (cy y hy).1 q hq).1
      exact hsz.2 q hq.1 i src k
    exact ⟨(rel hs).trans he, restrictHorizontal hc inter_subset_left rel,
      smoothz.congr (fun _ hq => congrArg e (rel hq))⟩
  refine ⟨V, isOpen_interior, ⟨hm, (hh.2 s hs.1).1⟩,
    l, r, i, O, Z, Q, hs, ht, oo, had, oz, zt, ?_, refpath, ?_⟩
  · intro y hy
    have my := cy y hy
    have hy' := hor y hy
    exact ⟨my.1.1, my.1.2, hy'.1, hy'.2.1, hy'.2.2,
      ⟨my.2, (hy'.2.1.2 t ht).1⟩,
      fun q hq => ⟨(inChart y my.1 q hq).1, inAdapted y my.1 q hq⟩⟩
  · intro k
    exact allOrders (windowUnique l r) e.open_target isOpen_Ioo oz mb G hG mG C e
      (fun y hy => (cy y hy).1.2) (fun q y => e (Q q y))
      (fun y hy q hq => (inChart y (cy y hy).1 q hq).2)
      R hr v (hv.mono sub)
      (fun y hy q hq => ((hor y hy).2.1.2 q hq).2 i
        (inChart y (cy y hy).1 q hq).1) k

variable {U : Set X → Prop}

private def Moves (b s t : ℝ) : Prop := (s ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ s)

omit [T2Space X] [FiniteDimensional ℝ E] in
private theorem prepend {A : System ι B E f} {γ : ℝ → S} {h : ℝ → X}
    {s t b : ℝ} (mv : Moves b s t) (step : CanStep U A γ h s t)
    (tail : Chain U A γ h t b) : Chain U A γ h s b := by
  by_cases e : s = b
  · have et : t = s := by
      rcases mv with m | m
      · exact le_antisymm (m.2.trans e.ge) m.1
      · exact le_antisymm m.2 (e.le.trans m.1)
    rw [← et]
    exact tail
  obtain ⟨N, d, W, hn, _, hd, hb, inc, dec, legs⟩ := tail
  have fst := legs 0 hn
  have hw : h t ∈ W 0 := by
    rw [← hd]
    exact fst.2.1.1
  obtain ⟨V, leg⟩ := step (W 0) fst.1 hw
  let d' (j : ℕ) : ℝ := match j with | 0 => s | k + 1 => d k
  let W' (j : ℕ) : Set X := match j with | 0 => V | k + 1 => W k
  refine ⟨N + 1, d', W', Nat.succ_pos _, fun eq => (e eq).elim, rfl, hb, ?_, ?_, ?_⟩
  · intro hsb
    have st : s ≤ t ∧ t ≤ b := by
      rcases mv with m | m
      · exact m
      · exact (e (le_antisymm hsb (m.1.trans m.2))).elim
    apply monotone_nat_of_le_succ
    intro j
    cases j with
    | zero =>
      change s ≤ d 0
      rw [hd]
      exact st.1
    | succ j => exact inc st.2 (Nat.le_succ j)
  · intro hbs
    have st : b ≤ t ∧ t ≤ s := by
      rcases mv with m | m
      · exact (e (le_antisymm (m.1.trans m.2) hbs)).elim
      · exact m
    apply antitone_nat_of_succ_le
    intro j
    cases j with
    | zero =>
      change d 0 ≤ s
      rw [hd]
      exact st.2
    | succ j => exact dec st.1 (Nat.le_succ j)
  · intro j hj
    cases j with
    | zero =>
      change Leg U A γ h s (d 0) V (W 0)
      rw [hd]
      exact leg
    | succ j => exact legs j (Nat.lt_of_succ_lt_succ hj)

private def Covered (R : ℝ → Prop) (b x : ℝ) : Prop :=
  ∀ t ∈ timeInterval, Moves b x t → R t

private theorem transfer {R : ℝ → Prop} {b l r : ℝ} (hb : b ∈ timeInterval)
    (step : ∀ s ∈ window l r, ∀ t ∈ window l r, Moves b s t → R t → R s)
    {x y : ℝ} (hx : x ∈ window l r) (hy : y ∈ window l r) :
    Covered R b x → Covered R b y := by
  intro old u hu mu
  by_cases h : Moves b x u
  · exact old u hu h
  rcases mu with m | m
  · have ux : u < x := lt_of_not_ge (fun hxu => h (Or.inl ⟨hxu, m.2⟩))
    have wu : u ∈ window l r :=
      ⟨hu, lt_of_lt_of_le hy.2.1 m.1, ux.trans hx.2.2⟩
    rcases le_total x b with xb | bx
    · exact step u wu x hx (Or.inl ⟨ux.le, xb⟩)
        (old x hx.1 (Or.inl ⟨le_rfl, xb⟩))
    · have wb : b ∈ window l r :=
        ⟨hb, lt_of_lt_of_le wu.2.1 m.2, lt_of_le_of_lt bx hx.2.2⟩
      exact step u wu b wb (Or.inl ⟨m.2, le_rfl⟩)
        (old b hb (Or.inr ⟨le_rfl, bx⟩))
  · have xu : x < u := lt_of_not_ge (fun hux => h (Or.inr ⟨m.1, hux⟩))
    have wu : u ∈ window l r :=
      ⟨hu, hx.2.1.trans xu, lt_of_le_of_lt m.2 hy.2.2⟩
    rcases le_total b x with bx | xb
    · exact step u wu x hx (Or.inr ⟨bx, xu.le⟩)
        (old x hx.1 (Or.inr ⟨bx, le_rfl⟩))
    · have wb : b ∈ window l r :=
        ⟨hb, lt_of_lt_of_le hx.2.1 xb, lt_of_le_of_lt m.1 wu.2.2⟩
      exact step u wu b wb (Or.inr ⟨le_rfl, m.1⟩)
        (old b hb (Or.inl ⟨xb, le_rfl⟩))

omit [T2Space X] [FiniteDimensional ℝ E] in
/-- Finite subdivision by interval continuation. Reachability by a finite
compatible chain from every intervening point is locally invariant.
Prepending a leg shrinks its domain against the already constructed tail.
At the terminal point the initial chain has exactly one leg. -/
theorem assemble {A : System ι B E f} {γ : ℝ → S} {h : ℝ → X}
    {a b : ℝ} (ha : a ∈ timeInterval) (hb : b ∈ timeInterval)
    (cover : ∀ u ∈ uIcc a b, ∃ l r, u ∈ window l r ∧
      ∀ s ∈ window l r, ∀ t ∈ window l r, CanStep U A γ h s t) :
    Chain U A γ h a b := by
  let R (x : ℝ) := Chain U A γ h x b
  have one : R b := by
    obtain ⟨l, r, hbr, step⟩ := cover b right_mem_uIcc
    obtain ⟨V, hv⟩ := step b hbr b hbr univ isOpen_univ (mem_univ _)
    let W (j : ℕ) : Set X := match j with | 0 => V | _ + 1 => univ
    refine ⟨1, fun _ => b, W, le_rfl, fun _ => rfl, rfl, rfl,
      fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, ?_⟩
    intro j hj
    cases j with
    | zero => exact hv
    | succ j => exact (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hj)).elim
  have base : Covered R b b := by
    intro t _ ht
    have et : t = b := by
      rcases ht with m | m <;> exact le_antisymm m.2 m.1
    rw [et]
    exact one
  have sub : uIcc a b ⊆ timeInterval := (convex_Icc _ _).ordConnected.uIcc_subset ha hb
  have all : ∀ x ∈ uIcc a b, Covered R b x := by
    refine propagate (D := uIcc a b) isPreconnected_Icc (Covered R b) ?_ b right_mem_uIcc base
    intro x hx
    obtain ⟨l, r, hxr, legs⟩ := cover x hx
    have step : ∀ s ∈ window l r, ∀ t ∈ window l r, Moves b s t → R t → R s := by
      intro s hs t ht mv tail
      exact prepend mv (legs s hs t ht) tail
    refine ⟨l, r, hxr.2, ?_⟩
    intro y hy hyi
    have hyr : y ∈ window l r := ⟨sub hyi, hy⟩
    exact ⟨transfer hb step hxr hyr, transfer hb step hyr hxr⟩
  apply all a left_mem_uIcc a ha
  rcases le_total a b with hab | hba
  · exact Or.inl ⟨le_rfl, hab⟩
  · exact Or.inr ⟨hba, le_rfl⟩

private theorem brackets (s : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {v : ℝ}
    (hv : v ∈ uIcc (s 0) (s N)) :
    ∃ j < N, v ∈ uIcc (s j) (s (j+1)) := by
  induction N with
  | zero => exact (Nat.not_succ_le_zero _ hN).elim
  | succ N ih =>
    by_cases nz : N = 0
    · subst N
      exact ⟨0, Nat.zero_lt_succ _, hv⟩
    have sub : uIcc (s 0) (s (N+1)) ⊆ uIcc (s 0) (s N) ∪ uIcc (s N) (s (N+1)) :=
      uIcc_subset_uIcc_union_uIcc
    rcases sub hv with h | h
    · obtain ⟨j,hj,hv'⟩ := ih (Nat.pos_of_ne_zero nz) h
      exact ⟨j, Nat.lt_succ_of_lt hj, hv'⟩
    · exact ⟨N, Nat.lt_succ_self _, h⟩

/-- A finite chain subordinate to a prescribed family exists precisely
when the family covers the lifted segment. Nothing is required outside
that segment, even for the two boundary windows. -/
theorem chain_iff_cover (hg : SmoothPath A γ) (hl : PrescribedTime A γ)
    {h : ℝ → X} (hh : Horizontal A γ timeInterval h) {a b : ℝ}
    (ha : a ∈ timeInterval) (hb : b ∈ timeInterval) :
    Chain U A γ h a b ↔ ∀ u ∈ uIcc a b, ∃ O, IsOpen O ∧ h u ∈ O ∧ U O := by
  constructor
  · rintro ⟨N, s, V, hN, _, h0, h1, _, _, legs⟩ u hu
    obtain ⟨j,hj,huj⟩ := brackets s hN (v := u) (by rw [h0,h1]; exact hu)
    obtain ⟨_,hx,l,r,i,O,Z,Q,hs,ht,ho,sel,_,_,maps,ref,_⟩ := legs j hj
    have mid : u ∈ window l r :=
      ((convex_Icc (0 : ℝ) 1).inter (convex_Ioo l r)).ordConnected.uIcc_subset hs ht huj
    have im := (maps _ hx).2.2.2.2.2.2 u mid
    rw [ref u mid] at im
    exact ⟨O,ho,im.2,sel⟩
  · intro cover
    have sub : uIcc a b ⊆ timeInterval := (convex_Icc _ _).ordConnected.uIcc_subset ha hb
    exact assemble ha hb fun u hu => localLegs U A γ hl hg h hh u (sub hu) (cover u hu)

theorem chain_of_complete (lin : Homogeneous A) (hc : Complete A)
    (hg : SmoothPath A γ) {a b : ℝ} (ha : a ∈ timeInterval) (hb : b ∈ timeInterval)
    {x : X} (hx : f x = γ a) :
    ∃ h, h a = x ∧ SmoothLift A h ∧ Horizontal A γ timeInterval h ∧
      (∀ c, c a = x → Horizontal A γ timeInterval c → Set.EqOn c h timeInterval) ∧
      ∀ U : Set X → Prop, Chain U A γ h a b ↔
        ∀ u ∈ uIcc a b, ∃ O, IsOpen O ∧ h u ∈ O ∧ U O := by
  have hl := prescribedTime lin hc hg
  obtain ⟨h, h0, hs, hh⟩ := hl a ha x hx
  exact ⟨h, h0, hs, hh, fun c hcx hch => uniqueLift hg hch hh a ha (hcx.trans h0.symm),
    fun _ => chain_iff_cover hg hl hh ha hb⟩

end Coordinates
end HorizontalChain
end NzLean.HolomorphicConnections
end
