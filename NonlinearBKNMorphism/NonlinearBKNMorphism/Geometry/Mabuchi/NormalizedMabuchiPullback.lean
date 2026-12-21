import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UrysohnsLemma

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

/- Source: Harmonic maps to (ℋ₀,g_{L²}), proof of Proposition 5.27,
   line 2212. This is the pullback calculation underlying invariance
   of the induced metric. We use holomorphic parametrizations, real
   alternating forms and the period description of the real class.
   The identity component has the compact-open topology. The differential
   is evaluated on variations in the space of Kähler forms. -/

abbrev Seg := {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1}

def t0 : Seg := ⟨0, le_rfl, zero_le_one⟩
def t1 : Seg := ⟨1, zero_le_one, le_rfl⟩

private lemma postAt {X Z W : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [TopologicalSpace W] {x : X}
    {a : X → Z} {b : Z → W} (ha : ContinuousAt a x)
    (hb : ContinuousAt b (a x)) : ContinuousAt (fun q => b (a q)) x := by
  intro U hU
  exact ha (hb hU)

private lemma continuousAt_of_near {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {x : X} {a b : X → Z}
    (he : a =ᶠ[𝓝 x] b) (hc : ContinuousAt b x) : ContinuousAt a x := by
  have hs : {y : X | a y = b y} ∈ 𝓝 x := he
  have hx : a x = b x := mem_of_mem_nhds hs
  intro U hU
  change U ∈ 𝓝 (a x) at hU
  rw [hx] at hU
  have hn : ∀ᶠ y in 𝓝 x, b y ∈ U := hc hU
  change ∀ᶠ y in 𝓝 x, a y ∈ U
  filter_upwards [hs,hn] with y hy hyU
  change a y = b y at hy
  rw [hy]
  exact hyU

/- A chart interpolation with a cutoff. Its last-time map fixes the
   diagonal and equals the second projection near the specified point. -/
private lemma localStep (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace E Y] (x : Y) :
    ∃ J : Seg × Y × Y → Y, Continuous J ∧
      (∀ p : Y × Y, J (t0,p) = p.1) ∧
      (∀ y : Y, J (t1,y,y) = y) ∧
      (∀ᶠ p : Y × Y in 𝓝 (x,x), J (t1,p) = p.2) := by
  classical
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let U := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hu : x ∈ U := ⟨hx, Metric.mem_ball_self hr⟩
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    exact inter_mem (e.open_source.mem_nhds hy.1)
      ((e.continuousAt hy.1) (Metric.isOpen_ball.mem_nhds hy.2))
  let D := U ×ˢ U
  have hD : IsOpen D := hU.prod hU
  have hd : (x,x) ∈ D := ⟨hu,hu⟩
  obtain ⟨A,hA,hAc,hAD⟩ := exists_mem_nhds_isClosed_subset (hD.mem_nhds hd)
  have hint : (x,x) ∈ interior A := mem_interior_iff_mem_nhds.mpr hA
  obtain ⟨B,hB,hBc,hBA⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_interior.mem_nhds hint)
  have hdis : Disjoint (interior A)ᶜ B :=
    Set.disjoint_left.mpr fun _ ha hb => ha (hBA hb)
  obtain ⟨a,ha0,ha1,har⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hBc hdis
  let w (p : Seg × Y × Y) : ℝ := p.1.val * a p.2
  have hw : Continuous w :=
    (continuous_subtype_val.comp continuous_fst).mul (a.continuous.comp continuous_snd)
  let L (p : Seg × Y × Y) : E :=
    (1 - w p) • e p.2.1 + w p • e p.2.2
  let J (p : Seg × Y × Y) : Y :=
    if p.2 ∈ D then e.symm (L p) else p.2.1
  have Jzero (p : Seg × Y × Y) (hz : w p = 0) : J p = p.2.1 := by
    by_cases hp : p.2 ∈ D
    · simp only [J, ite_eq_left hp, L, hz, sub_zero, one_smul, zero_smul, add_zero]
      exact e.left_inv hp.1.1
    · simp only [J, ite_eq_right hp]
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr ?_
    intro p
    have hs : ContinuousAt (fun q : Seg × Y × Y => q.2) p := continuous_snd.continuousAt
    have hfst : ContinuousAt (fun q : Seg × Y × Y => q.2.1) p :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hsnd : ContinuousAt (fun q : Seg × Y × Y => q.2.2) p :=
      (continuous_snd.comp continuous_snd).continuousAt
    by_cases hp : p.2 ∈ D
    · have hw0 : 0 ≤ w p := mul_nonneg p.1.property.1 (har p.2).1
      have hw1 : w p ≤ 1 := by
        calc
          w p ≤ (1 : ℝ) * 1 := mul_le_mul p.1.property.2 (har p.2).2
            (har p.2).1 zero_le_one
          _ = 1 := one_mul _
      have hL : L p ∈ e.target := by
        apply hball
        exact convex_ball (e x) r hp.1.2 hp.2.2 (sub_nonneg.mpr hw1) hw0
          (sub_add_cancel 1 (w p))
      have he1 : ContinuousAt (fun q : Seg × Y × Y => e q.2.1) p :=
        postAt hfst (e.continuousAt hp.1.1)
      have he2 : ContinuousAt (fun q : Seg × Y × Y => e q.2.2) p :=
        postAt hsnd (e.continuousAt hp.2.1)
      have hone : ContinuousAt (fun _ : Seg × Y × Y => (1 : ℝ)) p :=
        continuousAt_const
      have hLc : ContinuousAt L p :=
        ((hone.sub hw.continuousAt).smul he1).add (hw.continuousAt.smul he2)
      have hc : ContinuousAt (fun q => e.symm (L q)) p :=
        postAt hLc (e.symm.continuousAt hL)
      have heq : J =ᶠ[𝓝 p] (fun q => e.symm (L q)) := by
        have hnear : ∀ᶠ q : Seg × Y × Y in 𝓝 p, q.2 ∈ D := hs (hD.mem_nhds hp)
        filter_upwards [hnear] with q hq
        simp only [J, ite_eq_left hq]
      exact continuousAt_of_near heq hc
    · have hpa : p.2 ∈ Aᶜ := fun h => hp (hAD h)
      have heq : J =ᶠ[𝓝 p] (fun q => q.2.1) := by
        have hnear : ∀ᶠ q : Seg × Y × Y in 𝓝 p, q.2 ∈ Aᶜ :=
          hs (hAc.isOpen_compl.mem_nhds hpa)
        filter_upwards [hnear] with q hq
        have hz : a q.2 = 0 := ha0 (fun h => hq (interior_subset h))
        exact Jzero q (by simp only [w, hz, mul_zero])
      exact continuousAt_of_near heq hfst
  · intro p
    apply Jzero
    exact zero_mul (a p)
  · intro y
    by_cases hy : (y,y) ∈ D
    · have he : L (t1,y,y) = e y := by
        dsimp only [L]
        rw [← add_smul, sub_add_cancel, one_smul]
      simp only [J, ite_eq_left hy, he]
      exact e.left_inv hy.1.1
    · simp only [J, ite_eq_right hy]
  · filter_upwards [hD.mem_nhds hd, hB] with p hp hpb
    have ha : a p = 1 := ha1 hpb
    simp only [J, ite_eq_left hp, L, w, t1, ha, one_mul, sub_self, zero_smul,
      one_smul, zero_add]
    exact e.left_inv hp.2.1

/- Finitely many chart interpolations supply a homotopy from the
   first projection to the second near the diagonal. -/
private lemma diagonalStep (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace E Y] :
    ∃ H : Seg × Y × Y → Y, Continuous H ∧
      (∀ p : Y × Y, H (t0,p) = p.1) ∧
      ∀ y : Y, ∀ᶠ p : Y × Y in 𝓝 (y,y), H (t1,p) = p.2 := by
  classical
  let J (x : Y) := Classical.choose (localStep E x)
  have hJ (x : Y) : Continuous (J x) ∧
      (∀ p : Y × Y, J x (t0,p) = p.1) ∧
      (∀ y : Y, J x (t1,y,y) = y) ∧
      (∀ᶠ p : Y × Y in 𝓝 (x,x), J x (t1,p) = p.2) :=
    Classical.choose_spec (localStep E x)
  let D (x : Y) := interior {p : Y × Y | J x (t1,p) = p.2}
  let U (x : Y) := (fun y : Y => (y,y)) ⁻¹' D x
  have hU (x : Y) : IsOpen (U x) :=
    isOpen_interior.preimage (continuous_id.prodMk continuous_id)
  have hcov : (Set.univ : Set Y) ⊆ ⋃ x, U x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (hJ x).2.2.2
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  have build (t : Finset Y) :
      ∃ H : Seg × Y × Y → Y, Continuous H ∧
        (∀ p : Y × Y, H (t0,p) = p.1) ∧
        (∀ y : Y, H (t1,y,y) = y) ∧
        ∀ x ∈ t, ∀ y ∈ U x, ∀ᶠ p : Y × Y in 𝓝 (y,y), H (t1,p) = p.2 := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun p => p.2.1, continuous_fst.comp continuous_snd,
        fun _ => rfl, fun _ => rfl, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨G,hG,hG0,hGd,hG1⟩ := ih
      obtain ⟨hj,hj0,hjd,_⟩ := hJ x
      let H (p : Seg × Y × Y) := J x (p.1, G p, p.2.2)
      have hc : Continuous H := hj.comp (continuous_fst.prodMk
        (hG.prodMk (continuous_snd.comp continuous_snd)))
      refine ⟨H,hc,?_,?_,?_⟩
      · intro p
        exact (hj0 (G (t0,p),p.2)).trans (hG0 p)
      · intro y
        dsimp only [H]
        rw [hGd, hjd]
      · intro a ha y hy
        rcases Finset.mem_insert.mp ha with he | ha
        · subst a
          let L (p : Y × Y) := (G (t1,p),p.2)
          have hL : Continuous L :=
            (hG.comp (continuous_const.prodMk continuous_id)).prodMk continuous_snd
          have hm : L (y,y) ∈ D x := by
            change (G (t1,y,y),y) ∈ D x
            rw [hGd]
            exact hy
          have ho : IsOpen (D x) := isOpen_interior
          have hn : ∀ᶠ p in 𝓝 (y,y), L p ∈ D x :=
            hL.continuousAt (ho.mem_nhds hm)
          filter_upwards [hn] with p hp
          have heq : J x (t1,L p) = (L p).2 := interior_subset hp
          exact heq
        · filter_upwards [hG1 a ha y hy] with p hp
          dsimp only [H]
          rw [hp,hjd]
  obtain ⟨H,hH,h0,_,h1⟩ := build s
  refine ⟨H,hH,h0,?_⟩
  intro y
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hxs,hy⟩ := Set.mem_iUnion.mp hx
  exact h1 x hxs y hy

/- Compactness gives a neighborhood of each map consisting of maps
   homotopic to it. A homotopy invariant is therefore locally constant
   and takes a single value throughout a connected subset. -/
private lemma connectedInvariant (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace E Y] (F : C(Y,Y) → ℝ)
    (hinv : ∀ a b : C(Y,Y), ∀ H : Seg × Y → Y, Continuous H →
      (∀ y, H (t0,y) = a y) → (∀ y, H (t1,y) = b y) → F b = F a)
    {S : Set C(Y,Y)} (hS : IsPreconnected S)
    {a b : C(Y,Y)} (ha : a ∈ S) (hb : b ∈ S) : F b = F a := by
  classical
  obtain ⟨J,hJ,h0,h1⟩ := diagonalStep E (Y := Y)
  let W := interior {p : Y × Y | J (t1,p) = p.2}
  have hw : IsOpen W := isOpen_interior
  have hd (y : Y) : (y,y) ∈ W := mem_interior_iff_mem_nhds.mpr (h1 y)
  have loc (u : C(Y,Y)) : ∀ᶠ v in 𝓝 u, F v = F u := by
    let q (p : C(Y,Y) × Y) : Y × Y := (u p.2,p.1 p.2)
    have hq : Continuous q := (u.continuous.comp continuous_snd).prodMk continuous_eval
    have hsub : ({u} : Set C(Y,Y)) ×ˢ (Set.univ : Set Y) ⊆ q ⁻¹' W := by
      rintro ⟨v,y⟩ ⟨hv,_⟩
      change v = u at hv
      subst v
      exact hd (u y)
    obtain ⟨V,B,hV,_,hu,hB,hVB⟩ := generalized_tube_lemma
      isCompact_singleton isCompact_univ (hw.preimage hq) hsub
    have huV : u ∈ V := hu (Set.mem_singleton u)
    filter_upwards [hV.mem_nhds huV] with v hv
    refine hinv u v (fun p => J (p.1,u p.2,v p.2)) ?_ ?_ ?_
    · exact hJ.comp (continuous_fst.prodMk
        ((u.continuous.comp continuous_snd).prodMk (v.continuous.comp continuous_snd)))
    · intro y
      exact h0 (u y,v y)
    · intro y
      have hmem : (v,y) ∈ V ×ˢ B := ⟨hv,hB (Set.mem_univ y)⟩
      have hm : q (v,y) ∈ W := hVB hmem
      have he : J (t1,q (v,y)) = (q (v,y)).2 := interior_subset hm
      exact he
  let P := {g : C(Y,Y) | F g = F a}
  have hp : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro u hu
    change ∀ᶠ v in 𝓝 u, F v = F a
    exact (loc u).mono fun _ h => h.trans hu
  have hpc : IsOpen Pᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro u hu
    change ∀ᶠ v in 𝓝 u, F v ≠ F a
    exact (loc u).mono fun _ h he => hu (h.symm.trans he)
  by_contra h
  have hcover : S ⊆ P ∪ Pᶜ := fun g _ => Classical.em (g ∈ P)
  obtain ⟨z,_,hz,hzc⟩ := hS P Pᶜ hp hpc hcover ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
  exact hzc hz

/- Real singular cubical cocycles. The last field is the cocycle
   equation on the six oriented faces of a continuous three-cube. -/
structure CubicalCocycle (Y : Type*) [TopologicalSpace Y] where
  val : (Seg × Seg → Y) → ℝ
  degenerate₁ : ∀ a : Seg → Y, Continuous a → val (fun p => a p.1) = 0
  degenerate₂ : ∀ a : Seg → Y, Continuous a → val (fun p => a p.2) = 0
  closed : ∀ q : Seg × Seg × Seg → Y, Continuous q →
    val (fun p => q (t1,p)) - val (fun p => q (t0,p)) =
      (val (fun p => q (p.1,t1,p.2)) - val (fun p => q (p.1,t0,p.2))) -
      (val (fun p => q (p.1,p.2,t1)) - val (fun p => q (p.1,p.2,t0)))

def sides {Y : Type*} (b : (Seg → Y) → ℝ) (s : Seg × Seg → Y) : ℝ :=
  (b (fun t => s (t1,t)) - b (fun t => s (t0,t))) -
  (b (fun t => s (t,t1)) - b (fun t => s (t,t0)))

/-- Testing the formal boundary against arbitrary edge coefficients
    expresses the vanishing of the boundary of a finite real chain. -/
def IsCycle {Y : Type*} {k : ℕ} (w : Fin k → ℝ)
    (s : Fin k → Seg × Seg → Y) : Prop :=
  ∀ b : (Seg → Y) → ℝ, (∑ i, w i * sides b (s i)) = 0

def period {Y : Type*} [TopologicalSpace Y] {k : ℕ} (c : CubicalCocycle Y)
    (w : Fin k → ℝ) (s : Fin k → Seg × Seg → Y) (g : Y → Y) : ℝ :=
  ∑ i, w i * c.val (g ∘ s i)

/- The side faces of the prisms cancel by the cycle equation. -/
private lemma prism {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    (c : CubicalCocycle Y) (w : Fin k → ℝ) (s : Fin k → Seg × Seg → Y)
    (hs : ∀ i, Continuous (s i)) (hz : IsCycle w s)
    (a b : Y → Y) (H : Seg × Y → Y) (hH : Continuous H)
    (h0 : ∀ y, H (t0,y) = a y) (h1 : ∀ y, H (t1,y) = b y) :
    period c w s b = period c w s a := by
  let edge (p : Seg → Y) := c.val (fun z => H (z.1,p z.2))
  apply sub_eq_zero.mp
  unfold period
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (hz edge)
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub]
  have he := c.closed (fun p => H (p.1,s i p.2))
    (hH.comp (continuous_fst.prodMk ((hs i).comp continuous_snd)))
  simp only [h0,h1] at he
  exact congrArg (fun t : ℝ => w i * t) he

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev RealCoord (n : ℕ) := Fin n × Bool → ℝ
abbrev Bilinear (n : ℕ) := Coord n →L[ℝ] Coord n →L[ℝ] ℝ

def complexify {n : ℕ} (p : RealCoord n) : Coord n := fun i =>
  (p (i,false) : ℂ) + (p (i,true) : ℂ) * Complex.I

/-- Biholomorphisms of the complex manifold. -/
structure Bihol (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] where
  e : Y ≃ₜ Y
  hol : MDifferentiable 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e
  invHol : MDifferentiable 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e.symm

/-- An inverse holomorphic chart with a measurable extension of its
    parametrization outside the open coordinate domain. -/
@[ext] structure Patch (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] where
  dom : Set (Coord n)
  param : Coord n → Y
  openDom : IsOpen dom
  openImage : IsOpen (param '' dom)
  meas : Measurable (param ∘ complexify)
  hol : ∀ z ∈ dom, MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) param z
  inverse : ∃ r : Y → Coord n, ∀ z ∈ dom, r (param z) = z ∧
    MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r (param z)

abbrev Forms (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :=
  Patch n Y → Coord n → Bilinear n

abbrev Components (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :=
  Patch n Y → Coord n → Coord n → Coord n → ℝ

/-- Smoothness, alternation, type (1,1), positivity and the cyclic
    exterior derivative equation in holomorphic coordinates. -/
def LocalKahler {n : ℕ} (D : Set (Coord n)) (A : Coord n → Bilinear n) : Prop :=
  ContDiffOn ℝ ∞ A D ∧ (∀ z, z ∉ D → A z = 0) ∧
  ∀ z ∈ D, (∀ a, A z a a = 0) ∧
    (∀ a b : Coord n, A z (Complex.I • a) (Complex.I • b) = A z a b) ∧
    (∀ a : Coord n, a ≠ 0 → 0 < A z a (Complex.I • a)) ∧
    ∀ a b c : Coord n, fderiv ℝ A z a b c + fderiv ℝ A z b c a +
      fderiv ℝ A z c a b = 0

def squarePoint (p : Seg × Seg) : ℝ × ℝ := (p.1.val,p.2.val)

/-- Smooth singular squares contained in coordinate neighborhoods. -/
structure Tile (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] where
  chart : Patch n Y
  param : ℝ × ℝ → Coord n
  smooth : ContDiff ℝ ∞ param
  inside : ∀ p : Seg × Seg, param (squarePoint p) ∈ chart.dom

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]

def reverseBihol (f : Bihol n Y) : Bihol n Y :=
  ⟨f.e.symm,f.invHol,f.hol⟩

def asMap (f : Bihol n Y) : C(Y,Y) := ⟨f.e,f.e.continuous⟩

/-- Membership in the identity component of the biholomorphism group
    with its compact-open topology. -/
def AutZero (f : Bihol n Y) : Prop :=
  ∃ S : Set C(Y,Y), IsPreconnected S ∧
    S ⊆ Set.range (fun g : Bihol n Y => asMap g) ∧
    (⟨id,continuous_id⟩ : C(Y,Y)) ∈ S ∧ asMap f ∈ S

variable [MeasurableSpace Y]

/-- The overlap law makes the chart components a covariant two-tensor.
    The coordinate transition is allowed on any neighborhood of z. -/
def Kahler (om : Forms n Y) : Prop :=
  (∀ c : Patch n Y, LocalKahler c.dom (om c)) ∧
  ∀ (c d : Patch n Y) (z : Coord n) (g : Coord n → Coord n),
    z ∈ c.dom → g z ∈ d.dom → DifferentiableAt ℂ g z →
    (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) →
    ∀ a b, om c z a b = om d (g z) (fderiv ℝ g z a) (fderiv ℝ g z b)

def face (T : Tile n Y) (p : Seg × Seg) : Y := T.chart.param (T.param (squarePoint p))

private lemma face_continuous (T : Tile n Y) : Continuous (face T) := by
  have hc : Continuous squarePoint :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous (T.param ∘ squarePoint) := T.smooth.continuous.comp hc
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  have hp' : ContinuousAt (T.param ∘ squarePoint) p := hp.continuousAt
  have hchart : ContinuousAt T.chart.param ((T.param ∘ squarePoint) p) :=
    (T.chart.hol _ (T.inside p)).continuousAt
  exact postAt (x := p) (a := T.param ∘ squarePoint) (b := T.chart.param) hp' hchart

/-- Integrate the two-form on the oriented singular square. -/
def area (om : Forms n Y) (T : Tile n Y) : ℝ :=
  let dt := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  ∫ s, (∫ t, om T.chart (T.param (s,t)) (fderiv ℝ T.param (s,t) (1,0))
      (fderiv ℝ T.param (s,t) (0,1)) ∂dt) ∂dt

/-- The integration pairing with a real singular cohomology class.
    Only values on cycles enter, so changing a cocycle by a
    coboundary leaves the represented class unchanged. -/
def Represents (om : Forms n Y) (c : CubicalCocycle Y) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ) (T : Fin k → Tile n Y),
    IsCycle w (fun i => face (T i)) →
    (∑ i, w i * area om (T i)) = period c w (fun i => face (T i)) id

/-- The Mabuchi space of Kähler forms in the reference real class,
    expressed by their common singular cohomology representative. -/
def H0 (omY om : Forms n Y) : Prop :=
  Kahler omY ∧ Kahler om ∧
    ∃ c : CubicalCocycle Y, Represents omY c ∧ Represents om c

abbrev MabuchiSpace (omY : Forms n Y) := {om : Forms n Y // H0 omY om}

def SmoothPotential (u : Y → ℝ) : Prop :=
  Continuous u ∧ ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom

/-- Real coordinates for i∂∂̄u, with dᶜu = -(du ∘ J)/2. -/
def ddc (u : Y → ℝ) : Components n Y := fun c z a b =>
  let H := fderiv ℝ (fderiv ℝ (u ∘ c.param)) z
  (H b (Complex.I • a) - H a (Complex.I • b)) / 2

/-- Differentiate the coefficients of a varying form on every fixed
    pair of coordinate tangent vectors. -/
def Velocity (γ : ℝ → Forms n Y) (A : Components n Y) : Prop :=
  ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ a b : Coord n,
    HasDerivAt (fun t => γ t c z a b) (A c z a b) (0 : ℝ)

def axis {m : ℕ} (j : Fin m × Bool) : Coord m := fun i =>
  if i = j.1 then (if j.2 = true then Complex.I else 1) else 0

/-- The coefficient of ω^n/n! on the ordered real and imaginary
    coordinate axes, computed by the alternating exterior-power formula. -/
def volumeCoefficient {m : ℕ} (A : Bilinear m) : ℝ :=
  (∑ σ : Equiv.Perm (Fin m × Bool),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin m, A (axis (σ (i,false))) (axis (σ (i,true)))) /
    ((2 : ℝ)^m * (m.factorial : ℝ))

def coordinateVolume (om : Forms n Y) (c : Patch n Y) : Measure (RealCoord n) :=
  ((Measure.pi (fun _ : Fin n × Bool => (volume : Measure ℝ))).restrict
    (complexify ⁻¹' c.dom)).withDensity
      (fun p => ENNReal.ofReal (volumeCoefficient (om c (complexify p))))

def chartVolume (om : Forms n Y) (c : Patch n Y) : Measure Y :=
  Measure.map (c.param ∘ complexify) (coordinateVolume om c)

/-- Glue the local volume measures by taking their least upper bound
    in the measure lattice. Each local measure is zero off its chart. -/
def dV (om : Forms n Y) : Measure Y := sSup (Set.range (chartVolume om))

private lemma chart_le (om : Forms n Y) (c : Patch n Y) : chartVolume om c ≤ dV om := by
  unfold dV
  exact le_sSup ⟨c,rfl⟩

variable [BorelSpace Y]

/-- Postcompose a holomorphic parametrization by f, keeping its
    coordinate domain fixed. -/
def move (f : Bihol n Y) (c : Patch n Y) : Patch n Y where
  dom := c.dom
  param := f.e ∘ c.param
  openDom := c.openDom
  openImage := by
    simpa only [Set.image_image, Function.comp_def] using f.e.isOpenMap _ c.openImage
  meas := f.e.continuous.measurable.comp c.meas
  hol z hz := (f.hol (c.param z)).comp z (c.hol z hz)
  inverse := by
    obtain ⟨r,hr⟩ := c.inverse
    refine ⟨r ∘ f.e.symm, ?_⟩
    intro z hz
    constructor
    · simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact (hr z hz).1
    · have hh : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r
          (f.e.symm (f.e (c.param z))) := by
        rw [f.e.symm_apply_apply]
        exact (hr z hz).2
      exact hh.comp (f.e (c.param z)) (f.invHol (f.e (c.param z)))

private lemma move_reverse (f : Bihol n Y) (c : Patch n Y) :
    move f (move (reverseBihol f) c) = c := by
  refine Patch.ext rfl ?_
  funext z
  exact f.e.apply_symm_apply (c.param z)

/-- In parametrizations, pullback satisfies c* (f*ω) = (f ∘ c)*ω. -/
def pull (f : Bihol n Y) (om : Forms n Y) : Forms n Y := fun c => om (move f c)

private lemma pull_kahler (f : Bihol n Y) {om : Forms n Y} (h : Kahler om) :
    Kahler (pull f om) := by
  refine ⟨fun c => h.1 (move f c), ?_⟩
  intro c d z g hz hg hd he a b
  exact h.2 (move f c) (move f d) z g hz hg hd
    (he.mono fun _ hxy => congrArg (fun y => f.e y) hxy) a b

def moveTile (f : Bihol n Y) (T : Tile n Y) : Tile n Y :=
  ⟨move f T.chart,T.param,T.smooth,T.inside⟩

/-- The identity component acts trivially on all periods. -/
lemma pull_in_class [CompactSpace Y] [T2Space Y] (f : Bihol n Y) (hf : AutZero f)
    {omY om : Forms n Y} (hom : H0 omY om) : H0 omY (pull f om) := by
  obtain ⟨S,hS,_,hi,hfS⟩ := hf
  obtain ⟨href,hk,c,hc0,hc⟩ := hom
  refine ⟨href,pull_kahler f hk,c,hc0,?_⟩
  intro k w T hz
  let s (i : Fin k) := face (T i)
  let T' (i : Fin k) := moveTile f (T i)
  have hz' : IsCycle w (fun i => face (T' i)) := by
    intro b
    exact hz (fun p => b (f.e ∘ p))
  refine (hc k w T' hz').trans ?_
  let F (g : C(Y,Y)) := period c w s g
  have he : F (asMap f) = F (⟨id,continuous_id⟩ : C(Y,Y)) := by
    refine connectedInvariant (Coord n) F ?_ hS hi hfS
    intro a b H hH h0 h1
    exact prism c w s (fun i => face_continuous (T i)) hz a b H hH h0 h1
  exact he

/-- The self-map P_f of the space of Kähler forms in the fixed class. -/
def mabuchiPullback [CompactSpace Y] [T2Space Y] (omY : Forms n Y)
    (f : Bihol n Y) (hf : AutZero f) (om : MabuchiSpace omY) : MabuchiSpace omY :=
  ⟨pull f om.val,pull_in_class f hf om.property⟩

/-- Pullback acts linearly on the coefficient velocities. -/
def differential (f : Bihol n Y) : Components n Y →ₗ[ℝ] Components n Y where
  toFun A c := A (move f c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_velocity (f : Bihol n Y) (γ : ℝ → Forms n Y) (A : Components n Y)
    (h : Velocity γ A) : Velocity (pull f ∘ γ) (differential f A) := by
  intro c z hz a b
  exact h (move f c) z hz a b

/-- In the holomorphic parametrization f ∘ c, both expressions use
    exactly the same real Hessian. This proves naturality of i∂∂̄. -/
lemma differential_ddc (f : Bihol n Y) (u : Y → ℝ) :
    differential f (ddc u) = ddc (u ∘ f.e) := by
  funext c z a b
  rfl

lemma pull_potential_velocity (f : Bihol n Y) (γ : ℝ → Forms n Y)
    (u : Y → ℝ) (h : Velocity γ (ddc u)) :
    Velocity (pull f ∘ γ) (ddc (u ∘ f.e)) := by
  rw [← differential_ddc f u]
  exact pull_velocity f γ (ddc u) h

private lemma smooth_pull (f : Bihol n Y) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) : SmoothPotential (n := n) (u ∘ f.e) :=
  ⟨hu.1.comp f.e.continuous, fun c => hu.2 (move f c)⟩

private lemma push_le {X : Type*} [MeasurableSpace X]
    {g : X → X} (hg : Measurable g) {μ ν : Measure X}
    (h : μ ≤ ν) : Measure.map g μ ≤ Measure.map g ν := by
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [Measure.map_apply hg hs, Measure.map_apply hg hs]
  exact Measure.le_iff.mp h _ (hg hs)

private lemma undo_map (e : Y ≃ₜ Y) (μ : Measure Y) :
    Measure.map e.symm (Measure.map e μ) = μ := by
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
  have he : (e.symm : Y → Y) ∘ e = id := funext e.symm_apply_apply
  rw [he, Measure.map_id]

private lemma move_volume (f : Bihol n Y) (om : Forms n Y) (c : Patch n Y) :
    Measure.map f.e (chartVolume (pull f om) c) = chartVolume om (move f c) := by
  change Measure.map f.e (Measure.map (c.param ∘ complexify)
      (coordinateVolume (pull f om) c)) =
    Measure.map (f.e ∘ (c.param ∘ complexify)) (coordinateVolume (pull f om) c)
  exact Measure.map_map f.e.continuous.measurable c.meas

/-- The exterior-power coefficient in c for f*ω agrees with that
    in f ∘ c for ω. The inverse biholomorphism supplies the reverse
    inequality between the glued measures. -/
lemma pull_volume (f : Bihol n Y) (om : Forms n Y) :
    Measure.map f.e (dV (pull f om)) = dV om := by
  have hle : dV (pull f om) ≤ Measure.map f.e.symm (dV om) := by
    unfold dV
    refine sSup_le ?_
    rintro μ ⟨c,rfl⟩
    have h := push_le f.e.symm.continuous.measurable (chart_le om (move f c))
    rw [← move_volume f om c, undo_map] at h
    exact h
  apply le_antisymm
  · have h := push_le f.e.continuous.measurable hle
    exact h.trans (le_of_eq (undo_map f.e.symm (dV om)))
  · unfold dV
    refine sSup_le ?_
    rintro μ ⟨c,rfl⟩
    have h := push_le f.e.continuous.measurable
      (chart_le (pull f om) (move (reverseBihol f) c))
    rw [move_volume,move_reverse] at h
    exact h

/-- Change variables along the measurable equivalence underlying f. -/
lemma integral_pull (f : Bihol n Y) (om : Forms n Y) (u : Y → ℝ) :
    (∫ y, u (f.e y) ∂(dV (pull f om))) = ∫ y, u y ∂(dV om) := by
  let e : Y ≃ᵐ Y :=
    { toEquiv := f.e.toEquiv
      measurable_toFun := f.e.continuous.measurable
      measurable_invFun := f.e.symm.continuous.measurable }
  have hm : Measure.map e (dV (pull f om)) = dV om := pull_volume f om
  rw [← hm]
  exact (integral_map_equiv e u).symm

/-- The differential of P_f is characterized along variations through
    ω. Its two evaluations identify the transported tangent potentials.
    Applying change of variables to u, v and uv gives the two zero-mean
    identities and preservation of the Mabuchi pairing. -/
lemma normalizedMabuchiPullback [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (omY om : Forms n Y) (f : Bihol n Y) (hf : AutZero f) (hom : H0 omY om)
    (u v : Y → ℝ) (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v)
    (hu0 : (∫ y, u y ∂(dV om)) = 0) (hv0 : (∫ y, v y ∂(dV om)) = 0) :
    H0 omY (pull f om) ∧
    (∀ (γ : ℝ → Forms n Y) (A : Components n Y), γ 0 = om →
      Velocity γ A → Velocity (pull f ∘ γ) (differential f A)) ∧
    differential f (ddc u) = ddc (u ∘ f.e) ∧
    differential f (ddc v) = ddc (v ∘ f.e) ∧
    (∀ γ : ℝ → MabuchiSpace omY, (γ 0).val = om →
      (mabuchiPullback omY f hf (γ 0)).val = pull f om ∧
      (Velocity (fun t => (γ t).val) (ddc u) →
        Velocity (fun t => (mabuchiPullback omY f hf (γ t)).val) (ddc (u ∘ f.e))) ∧
      (Velocity (fun t => (γ t).val) (ddc v) →
        Velocity (fun t => (mabuchiPullback omY f hf (γ t)).val) (ddc (v ∘ f.e)))) ∧
    SmoothPotential (n := n) (u ∘ f.e) ∧ SmoothPotential (n := n) (v ∘ f.e) ∧
    Measure.map f.e (dV (pull f om)) = dV om ∧
    (∫ y, u (f.e y) ∂(dV (pull f om))) = 0 ∧
    (∫ y, v (f.e y) ∂(dV (pull f om))) = 0 ∧
    (∫ y, u (f.e y) * v (f.e y) ∂(dV (pull f om))) =
      ∫ y, u y * v y ∂(dV om) := by
  refine ⟨pull_in_class f hf hom,
    fun γ A _ h => pull_velocity f γ A h,
    differential_ddc f u, differential_ddc f v, ?_,
    smooth_pull f hu, smooth_pull f hv, pull_volume f om,
    (integral_pull f om u).trans hu0, (integral_pull f om v).trans hv0,
    integral_pull f om (fun y => u y * v y)⟩
  intro γ hγ
  exact ⟨congrArg (pull f) hγ,
    pull_potential_velocity f (fun t => (γ t).val) u,
    pull_potential_velocity f (fun t => (γ t).val) v⟩

end NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

end
