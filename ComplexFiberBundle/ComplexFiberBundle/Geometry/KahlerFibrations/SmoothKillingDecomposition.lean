import ComplexFiberBundle.Geometry.KahlerFibrations.KillingFieldComponents
import ComplexFiberBundle.Geometry.ChernConnections.ChernEvaluationSmooth
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Choose

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.Lemma66

namespace ComplexFiberBundle.Geometry.KahlerFibrations

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, Fiberwise Kähler metrics,
proof of Proposition 4.10, source line 1570.
This is the smooth choice of the two infinitesimal automorphisms in
one coefficient of the difference of Dolbeault operators.
The parameter domain is open in ℂⁿ. Fields are recorded in the
preferred holomorphic tangent coordinates used by Lemma66. -/

variable {E Y B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Joint real smoothness of a family of vertical (1,0) tangent fields
in all the product charts. Values outside U play no role. -/
def SmoothVerticalFamily (U : Set B) (b : B → Y → E) : Prop :=
  ∀ a : Y, ContDiffOn ℝ ∞ (fun q : B × E => vectorIn (b q.1) a q.2)
    (U ×ˢ (chartAt E a).target)

private theorem evaluation_smooth {U : Set B} {b : B → Y → E}
    (hb : SmoothVerticalFamily U b) (y : Y) :
    ContDiffOn ℝ ∞ (fun s => b s y) U := by
  have hi : ContDiffOn ℝ ∞ (fun s : B => (s, chartAt E y y)) U :=
    contDiff_id.contDiffOn.prodMk contDiffOn_const
  have h := (hb y).comp hi
    (fun s hs => ⟨hs, (chartAt E y).map_source (mem_chart_source E y)⟩)
  exact h.congr (fun s _ => (vectorIn_center (b s) y).symm)

/-- A linear section of a range, with no injectivity assumption on L. -/
private theorem section_of_range {A D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup D] [Module ℝ D] (L : A →ₗ[ℝ] D) :
    ∃ R : LinearMap.range L →ₗ[ℝ] A, ∀ w, L (R w) = w.val := by
  classical
  let e := Module.Free.chooseBasis ℝ (LinearMap.range L)
  have hx : ∀ i, ∃ u, L u = (e i).val := fun i => (e i).property
  choose u hu using hx
  let R := e.constr ℝ u
  have he : L.comp R = (LinearMap.range L).subtype := by
    apply e.ext
    intro i
    change L (e.constr ℝ u (e i)) = (e i).val
    rw [e.constr_basis]
    exact hu i
  exact ⟨R, fun w => congrArg (fun f : LinearMap.range L →ₗ[ℝ] D => f w) he⟩

/-- Point evaluations followed by real covectors separate the range.
The imported finite-dimensional linear-tests theorem expresses each
coordinate functional using finitely many of these observations. -/
private theorem coordinate_smooth {C : Type*} {F : Submodule ℝ (C → E)}
    [FiniteDimensional ℝ F] {t : B → F} {U : Set B}
    (ht : ∀ y, ContDiffOn ℝ ∞ (fun s => (t s).val y) U)
    (L : Module.Dual ℝ F) : ContDiffOn ℝ ∞ (fun s => L (t s)) U := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let test (j : C × (E →L[ℝ] ℝ)) : Module.Dual ℝ F :=
    j.2.toLinearMap.comp ((LinearMap.proj j.1).comp F.subtype)
  have sep : ∀ w : F, (∀ j, test j w = 0) → w = 0 := by
    intro w h
    apply Subtype.ext
    funext y
    change w.val y = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro l
    exact h (y, LinearMap.toContinuousLinearMap l)
  have hs : ∀ j, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (fun s => test j (t s)) U := by
    intro j
    apply contMDiffOn_iff_contDiffOn.mpr
    have hc : ContDiffOn ℝ ∞ (fun z : E => j.2 z) univ := j.2.contDiff.contDiffOn
    exact hc.comp (ht j.1) (fun _ _ => mem_univ _)
  exact contMDiffOn_iff_contDiffOn.mp
    (ChernConnection.contMDiffOn_of_linear_tests (v := t) test sep hs L)

/-- A real linear lift into global Killing fields is jointly smooth
when all point evaluations of its finite-dimensional input are smooth. -/
private theorem smooth_lift {C : Type*} {F : Submodule ℝ (C → E)}
    [FiniteDimensional ℝ F] {t : B → F} {U : Set B} {G : Kahler E Y}
    (ht : ∀ y, ContDiffOn ℝ ∞ (fun s => (t s).val y) U)
    (R : F →ₗ[ℝ] kahlerKillingFields G) :
    SmoothVerticalFamily U (fun s => (R (t s)).val) := by
  classical
  let b := Module.finBasis ℝ F
  intro a
  let S := U ×ˢ (chartAt E a).target
  let term (i : Fin (Module.finrank ℝ F)) (q : B × E) :=
    b.repr (t q.1) i • vectorIn (R (b i)).val a q.2
  have rep : (fun q : B × E => vectorIn (R (t q.1)).val a q.2) =
      fun q => ∑ i, term i q := by
    funext q
    let y := (chartAt E a).symm q.2
    let L : F →ₗ[ℝ] E := ((toChart (E := E) a y).restrictScalars ℝ).toLinearMap.comp
      ((LinearMap.proj y).comp ((kahlerKillingFields G).subtype.comp R))
    have he := congrArg (fun w : F => L w) (b.sum_repr (t q.1))
    simp only [map_sum, map_smul] at he
    exact he.symm
  have hterm (i : Fin (Module.finrank ℝ F)) : ContDiffOn ℝ ∞ (term i) S := by
    have hp : ContDiffOn ℝ ∞ (fun q : B × E => q.1) S :=
      (ContinuousLinearMap.fst ℝ B E).contDiff.contDiffOn
    have hq : ContDiffOn ℝ ∞ (fun q : B × E => q.2) S :=
      (ContinuousLinearMap.snd ℝ B E).contDiff.contDiffOn
    have hs : ContDiffOn ℝ ∞ (fun q : B × E => b.repr (t q.1) i) S :=
      (coordinate_smooth ht (b.coord i)).comp hp (fun _ h => h.1)
    have hv : ContDiffOn ℝ ∞ (fun q : B × E => vectorIn (R (b i)).val a q.2) S :=
      (holomorphicField_smooth (kahlerKilling_spec (R (b i))).1 a).comp hq
        (fun _ h => h.2)
    exact hs.smul hv
  have hsum (s : Finset (Fin (Module.finrank ℝ F))) :
      ContDiffOn ℝ ∞ (fun q => ∑ i ∈ s, term i q) S := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffOn_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  rw [rep]
  exact hsum Finset.univ

/-- Restrict the real linear map (v,w) ↦ v + iw to values on C. -/
private def sumOn (K : Submodule ℝ (Y → E)) (C : Set Y) :
    (K × K) →ₗ[ℝ] (C → E) :=
  LinearMap.pi fun y : C =>
    let ev : K →ₗ[ℝ] E := (LinearMap.proj y.val).comp K.subtype
    ev.comp (LinearMap.fst ℝ K K) +
      (baseJ (E := E)).toLinearMap.comp (ev.comp (LinearMap.snd ℝ K K))

/-- For one component, lift its restricted complexified fields to pairs
of global real fields. First-jet uniqueness makes the restricted range
finite dimensional even when the whole manifold has infinitely many
components. -/
private theorem component_lifts (G : Kahler E Y) {U : Set B} {b : B → Y → E}
    (hb : SmoothVerticalFamily U b)
    (hm : ∀ s ∈ U, b s ∈ ChernConnection.ComplexSpan (kahlerKillingFields G))
    (x : Y) :
    ∃ v w : B → Y → E, SmoothVerticalFamily U v ∧ SmoothVerticalFamily U w ∧
      (∀ s, v s ∈ kahlerKillingFields G) ∧ (∀ s, w s ∈ kahlerKillingFields G) ∧
      ∀ s ∈ U, ∀ y ∈ connectedComponent x, b s y = v s y + Complex.I • w s y := by
  classical
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let K := kahlerKillingFields G
  let C := connectedComponent x
  let L := sumOn K C
  obtain ⟨R, hR⟩ := section_of_range L
  let J : (K × K) →ₗ[ℝ] (KillingJet E × KillingJet E) :=
    ((killingJetAt G x).comp (LinearMap.fst ℝ K K)).prod
      ((killingJetAt G x).comp (LinearMap.snd ℝ K K))
  have hker (q : K × K) (hq : J q = 0) : L q = 0 := by
    have hv : killingJetAt G x q.1 = 0 := congrArg Prod.fst hq
    have hw : killingJetAt G x q.2 = 0 := congrArg Prod.snd hq
    funext y
    change q.1.val y.val + Complex.I • q.2.val y.val = 0
    rw [zero_on_component_of_killingJet x q.1 hv y.val y.property,
      zero_on_component_of_killingJet x q.2 hw y.val y.property, smul_zero, add_zero]
  have hinj : Function.Injective (J.comp R) := by
    intro v w he
    have hj : J (R v - R w) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr he
    have hl := hker _ hj
    rw [map_sub, hR v, hR w] at hl
    exact Subtype.ext (sub_eq_zero.mp hl)
  letI : FiniteDimensional ℝ (LinearMap.range L) :=
    FiniteDimensional.of_injective (J.comp R) hinj
  have hmem (s : B) (hs : s ∈ U) : (fun y : C => b s y.val) ∈ LinearMap.range L := by
    obtain ⟨⟨v, w⟩, he⟩ := hm s hs
    refine ⟨(v, w), ?_⟩
    funext y
    exact congrFun he y.val
  let t : B → LinearMap.range L := fun s =>
    if hs : s ∈ U then ⟨fun y : C => b s y.val, hmem s hs⟩ else 0
  have heval (s : B) (hs : s ∈ U) (y : C) : (t s).val y = b s y.val := by
    simp only [t, dif_pos hs]
  have ht (y : C) : ContDiffOn ℝ ∞ (fun s => (t s).val y) U :=
    (evaluation_smooth hb y.val).congr (fun s hs => heval s hs y)
  let R₁ := (LinearMap.fst ℝ K K).comp R
  let R₂ := (LinearMap.snd ℝ K K).comp R
  refine ⟨fun s => (R₁ (t s)).val, fun s => (R₂ (t s)).val,
    smooth_lift (G := G) ht R₁, smooth_lift (G := G) ht R₂,
    fun s => (R₁ (t s)).property, fun s => (R₂ (t s)).property, ?_⟩
  intro s hs y hy
  have he := congrFun (hR (t s)) (⟨y, hy⟩ : C)
  exact (heval s hs ⟨y, hy⟩).symm.trans he.symm

private theorem component_nhds {x : Y} (e : OpenPartialHomeomorph Y E)
    (hx : x ∈ e.source) : connectedComponent x ∈ 𝓝 x := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  have hp : IsPreconnected (e.symm '' ball (e x) r) :=
    (convex_ball (e x) r).isPreconnected.image e.symm (e.symm.continuousOn.mono hsub)
  have hm : x ∈ e.symm '' ball (e x) r := ⟨e x, mem_ball_self hr, e.left_inv hx⟩
  have hs := hp.subset_connectedComponent hm
  have hb : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) r :=
    (e.continuousAt hx).tendsto (ball_mem_nhds _ hr)
  filter_upwards [e.open_source.mem_nhds hx, hb] with y hy hy'
  exact hs ⟨e y, hy', e.left_inv hy⟩

/-- A locally constant choice of family preserves joint smoothness,
fiber holomorphicity and the Killing equation. -/
private theorem glue_families {ι : Type*} (G : Kahler E Y) {U : Set B}
    (hU : IsOpen U) (c : Y → ι) (hc : ∀ x, ∀ᶠ y in 𝓝 x, c y = c x)
    (F : ι → B → Y → E) (hf : ∀ i, SmoothVerticalFamily U (F i))
    (hk : ∀ i s, F i s ∈ kahlerKillingFields G) :
    SmoothVerticalFamily U (fun s y => F (c y) s y) ∧
      ∀ s, (fun y => F (c y) s y) ∈ kahlerKillingFields G := by
  let v := fun s y => F (c y) s y
  have he (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) :
      ∀ᶠ t in 𝓝 z, ∀ s, vectorIn (v s) a t =
        vectorIn (F (c ((chartAt E a).symm z)) s) a t := by
    let e := chartAt E a
    filter_upwards [(e.symm.continuousAt hz).tendsto.eventually (hc (e.symm z))]
      with t ht
    intro s
    change toChart (E := E) a (e.symm t) (F (c (e.symm t)) s (e.symm t)) =
      toChart (E := E) a (e.symm t) (F (c (e.symm z)) s (e.symm t))
    rw [ht]
  change SmoothVerticalFamily U v ∧ ∀ s, v s ∈ kahlerKillingFields G
  constructor
  · intro a q hq
    let i := c ((chartAt E a).symm q.2)
    have hloc := (hf i a).contDiffAt
      ((hU.prod (chartAt E a).open_target).mem_nhds hq)
    have hp : Tendsto (fun r : B × E => r.2) (𝓝 q) (𝓝 q.2) :=
      continuous_snd.continuousAt.tendsto
    have eq : (fun r : B × E => vectorIn (v r.1) a r.2) =ᶠ[𝓝 q]
        (fun r => vectorIn (F i r.1) a r.2) := by
      filter_upwards [hp.eventually (he a q.2 hq.2)] with r hr
      exact hr r.1
    exact (hloc.congr_of_eventuallyEq eq).contDiffWithinAt
  · intro s
    have spec (i : ι) : HolomorphicField (F i s) ∧ Killing G.g (F i s) := hk i s
    change HolomorphicField (v s) ∧ Killing G.g (v s)
    constructor
    · intro a z hz
      let i := c ((chartAt E a).symm z)
      have eq : vectorIn (v s) a =ᶠ[𝓝 z] vectorIn (F i s) a :=
        (he a z hz).mono fun t ht => ht s
      have hd := ((spec i).1 a).differentiableAt ((chartAt E a).open_target.mem_nhds hz)
      exact (hd.congr_of_eventuallyEq eq).differentiableWithinAt
    · intro a z hz u w
      let i := c ((chartAt E a).symm z)
      have eq : vectorIn (v s) a =ᶠ[𝓝 z] vectorIn (F i s) a :=
        (he a z hz).mono fun t ht => ht s
      rw [eq.eq_of_nhds, eq.fderiv_eq]
      exact (spec i).2 a z hz u w

/-- Smooth decomposition of a jointly smooth family of complexified
infinitesimal Kähler automorphisms, coefficient by coefficient in the
local construction of Proposition 4.10. The splitting need not be unique. -/
theorem smoothKillingDecomposition (G : Kahler E Y) {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (b : (Fin n → ℂ) → Y → E)
    (hb : SmoothVerticalFamily U b)
    (hm : ∀ s ∈ U, b s ∈ ChernConnection.ComplexSpan (kahlerKillingFields G)) :
    ∃ v w : (Fin n → ℂ) → Y → E,
      SmoothVerticalFamily U v ∧ SmoothVerticalFamily U w ∧
      ∀ s ∈ U, (HolomorphicField (v s) ∧ Killing G.g (v s)) ∧
        (HolomorphicField (w s) ∧ Killing G.g (w s)) ∧
        ∀ y, b s y = v s y + Complex.I • w s y := by
  classical
  let C := Set.range (fun x : Y => connectedComponent x)
  let index : Y → C := fun y => ⟨connectedComponent y, y, rfl⟩
  have hi (y : Y) : ∀ᶠ z in 𝓝 y, index z = index y := by
    filter_upwards [component_nhds (chartAt E y) (mem_chart_source E y)] with z hz
    apply Subtype.ext
    change connectedComponent z = connectedComponent y
    rw [connectedComponent_eq hz]
  have hl : ∀ c : C, ∃ v w : (Fin n → ℂ) → Y → E,
      SmoothVerticalFamily U v ∧ SmoothVerticalFamily U w ∧
      (∀ s, v s ∈ kahlerKillingFields G) ∧ (∀ s, w s ∈ kahlerKillingFields G) ∧
      ∀ s ∈ U, ∀ y ∈ c.val, b s y = v s y + Complex.I • w s y := by
    rintro ⟨c, x, rfl⟩
    exact component_lifts G hb hm x
  choose V W hVW using hl
  have hv := glue_families G hU index hi V (fun c => (hVW c).1)
    (fun c => (hVW c).2.2.1)
  have hw := glue_families G hU index hi W (fun c => (hVW c).2.1)
    (fun c => (hVW c).2.2.2.1)
  refine ⟨fun s y => V (index y) s y, fun s y => W (index y) s y,
    hv.1, hw.1, ?_⟩
  intro s hs
  refine ⟨hv.2 s, hw.2 s, ?_⟩
  intro y
  exact (hVW (index y)).2.2.2.2 s hs y mem_connectedComponent

end ComplexFiberBundle.Geometry.KahlerFibrations

end
