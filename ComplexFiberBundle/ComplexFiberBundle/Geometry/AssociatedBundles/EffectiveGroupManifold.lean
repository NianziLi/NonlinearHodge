import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicActionQuotientAtlas
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedAtiyahClass
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle NzLean.ComplexGeometry.Theorem237
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.OrbitTest
open NzLean.HolomorphicConnections.CosetChart
open NzLean.HolomorphicConnections.QuotientCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

/-! Reconcile the centered-coordinate quotient and the principal bundle model.
An open-set complex derivative in finite dimension suffices for analytic
transition maps. No splitting of the ineffective subgroup is assumed. -/

section Charts
variable {E F V X Y Z : Type*}
   [NormedAddCommGroup E] [NormedSpace ℂ E]
   [NormedAddCommGroup F] [NormedSpace ℂ F]
   [NormedAddCommGroup V] [NormedSpace ℂ V]
   [TopologicalSpace X] [ChartedSpace E X]
   [TopologicalSpace Y] [ChartedSpace F Y]
   [TopologicalSpace Z] [ChartedSpace V Z]

lemma topAtlas [FiniteDimensional ℂ E]
    (h : ∀ e e' : OpenPartialHomeomorph X E, e ∈ atlas E X → e' ∈ atlas E X →
      DifferentiableOn ℂ (e.symm.trans e') (e.symm.trans e').source) :
    IsManifold 𝓘(ℂ,E) ⊤ X := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  let := FiniteDimensional.completeSpace ℂ E
  apply isManifold_of_contDiffOn
  intro e e' he he'
  let d := e.symm.trans e'
  change ContDiffOn ℂ ⊤ d (d.source ∩ Set.range (id : E → E))
  rw [Set.range_id, Set.inter_univ]
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd d.open_source
    (h e e' he he')).contDiffOn d.open_source.uniqueDiffOn

lemma upgrade [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] :
    IsManifold 𝓘(ℂ,E) ⊤ X := by
  apply topAtlas
  intro e e' he he'
  have d := StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,E)) he he'
  have hd := (mem_groupoid_of_pregroupoid.mp d).1
  let t := e.symm.trans e'
  change ContDiffOn ℂ 1 t (t.source ∩ Set.range (id : E → E)) at hd
  rw [Set.range_id, Set.inter_univ] at hd
  exact hd.differentiableOn (by simp)

lemma centered {f : X → Y} (x : X) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x ↔
    ContinuousAt f x ∧ DifferentiableAt ℂ (localMap E F f x) 0 := by
  rw [mdifferentiableAt_iff]
  let a := chartAt E x
  let b := chartAt F (f x)
  change _ ∧ DifferentiableWithinAt ℂ (fun z => b (f (a.symm z))) (range (id : E → E)) (a x) ↔ _
  rw [range_id, differentiableWithinAt_univ]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have he : DifferentiableAt ℂ (fun z => b (f (a.symm z))) ((0:E)+a x) := by rwa [zero_add]
    have h₁ := he.comp (0:E) (differentiableAt_id.add_const (a x))
    exact h₁.sub_const (b (f x))
  · intro h
    have he : DifferentiableAt ℂ (localMap E F f x) (a x - a x) := by rwa [sub_self]
    have h₁ := he.comp (f := fun z : E => z - a x) (a x) (differentiableAt_id.sub_const (a x))
    simpa [localMap,coord,uncoord,a,b,Function.comp_def] using
      h₁.add_const (b (f x))

lemma unary {f : X → Y} :
    ChartDiff E F f ↔ MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f := by
  constructor
  · rintro ⟨hc,hd⟩ x
    exact (centered x).mpr ⟨hc.continuousAt,hd x⟩
  · intro h
    exact ⟨h.continuous, fun x => ((centered x).mp (h x)).2⟩

lemma localDiff [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,F) 1 Y] {f : X → Y}
    (h : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f) (x : X) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧ DifferentiableOn ℂ (localMap E F f x) U := by
  let a := chartAt E x
  let b := chartAt F (f x)
  have hu : ∀ᶠ z in 𝓝 (0 : E), z + a x ∈ a.target :=
    (continuousAt_id.add_const (a x)).eventually_mem (a.open_target.mem_nhds
      (by simp only [id_eq, zero_add]; exact a.map_source (mem_chart_source E x)))
  have hv : ∀ᶠ z in 𝓝 (0 : E), f (uncoord E x z) ∈ b.source :=
    ((h.continuous.tendsto x).comp (uncoord_tendsto E x))
      (b.open_source.mem_nhds (mem_chart_source F (f x)))
  obtain ⟨U,hU,hopen,h0⟩ := mem_nhds_iff.mp (hu.and hv)
  refine ⟨U,hopen,h0,?_⟩
  intro z hz
  have h₁ := (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm (hU hz).1
  have h₂ := (mdifferentiable_chart (I := 𝓘(ℂ,F)) (f x)).mdifferentiableAt (hU hz).2
  have h₃ : DifferentiableAt ℂ (fun u => b (f (a.symm u))) (z + a x) :=
    mdifferentiableAt_iff_differentiableAt.mp (h₂.comp (z + a x) ((h _).comp (z + a x) h₁))
  exact ((h₃.comp z (differentiableAt_id.add_const (a x))).sub_const
    (b (f x))).differentiableWithinAt

lemma binary [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,F) 1 Y]
    [IsManifold 𝓘(ℂ,V) 1 Z] {a : X → Y → Z} :
    HolomorphicPair E F V a ↔
      MDifferentiable (𝓘(ℂ,E).prod 𝓘(ℂ,F)) 𝓘(ℂ,V) (fun p : X × Y => a p.1 p.2) := by
  have hxy : IsManifold (𝓘(ℂ,E).prod 𝓘(ℂ,F)) 1 (X × Y) := inferInstance
  let : ChartedSpace (E × F) (X × Y) := prodChartedSpace E X F Y
  rw [← modelWithCornersSelf_prod]
  constructor
  · rintro h ⟨x,y⟩
    exact (centered (x,y)).mpr ⟨h.1.continuousAt, pair_at h x y⟩
  · intro h
    let : IsManifold 𝓘(ℂ,E × F) 1 (X × Y) := by
      rw [modelWithCornersSelf_prod]
      exact hxy
    exact ⟨h.continuous, fun x y => localDiff h (x,y)⟩

end Charts

/-- The ordinary effective quotient, retaining the projection and its
holomorphic local sections through each point of the source. -/
structure EffectiveGroup (G Y : ComplexManifold.{0}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] where
  H : ComplexManifold.{0}
  [grp : Group H.carrier]
  [act : MulAction H.carrier Y.carrier]
  [faithful : FaithfulSMul H.carrier Y.carrier]
  q : G.carrier →* H.carrier
  onto : Function.Surjective q
  on_fiber : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y
  hol : MDifferentiable (modelI G) (modelI H) q
  local_sections : ∀ g, ∃ (U : Set H.carrier) (s : H.carrier → G.carrier),
    IsOpen U ∧ q g ∈ U ∧ s (q g) = g ∧
      ∀ z ∈ U, q (s z) = z ∧ MDifferentiableAt (modelI H) (modelI G) s z
  mul_hol : MDifferentiable ((modelI H).prod (modelI H)) (modelI H)
    (fun p : H.carrier × H.carrier => p.1 * p.2)
  inv_hol : MDifferentiable (modelI H) (modelI H) (fun g : H.carrier => g⁻¹)
  action : HolomorphicAction H Y

section Instances
variable {G Y : ComplexManifold.{0}} [Group G.carrier] [MulAction G.carrier Y.carrier]
  (D : EffectiveGroup G Y)

instance effectiveStructure : Group D.H.carrier := D.grp
instance effectiveAction : MulAction D.H.carrier Y.carrier := D.act
instance effectiveFaithful : FaithfulSMul D.H.carrier Y.carrier := D.faithful

end Instances

section Group
variable {R S G Y : ComplexManifold.{0}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]

/-- The group provided by the effective quotient atlas, with no
finite-dimensionality assumption on any auxiliary model of fields. -/
theorem effectiveGroupExists (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y) :
    Nonempty (EffectiveGroup G Y) := by
  let N := ineffective G.carrier Y.carrier
  let r := Module.finrank ℂ G.model -
    Module.finrank ℂ ↥(commonKernel G.model Y.model G.carrier Y.carrier 1)
  let A := Fin r → ℂ
  have hm : HolomorphicPair G.model G.model G.model
      (fun a b : G.carrier => a * b) := binary.mpr P.mul_hol
  have hi : ChartDiff G.model G.model (fun a : G.carrier => a⁻¹) :=
    unary.mpr P.inv_hol
  have ha : HolomorphicPair G.model Y.model Y.model
      (fun (g : G.carrier) (y : Y.carrier) => g • y) := binary.mpr h
  obtain ⟨hn,_,_,_,sur,_,ht,hc,C,act,hM,ops,hq,sec,_,he,hact,_⟩ :=
    holomorphicActionQuotientAtlas ⟨hm,hi⟩ ha
  let _ : N.Normal := hn
  let H := G.carrier ⧸ N
  let q : G.carrier →* H := QuotientGroup.mk' N
  let _ : T2Space H := ht
  let _ : SecondCountableTopology H := hc inferInstance
  let _ : ChartedSpace A H := C
  let _ : IsManifold 𝓘(ℂ,A) 1 H := hM
  let _ : IsManifold 𝓘(ℂ,A) ⊤ H := upgrade
  let _ : MulAction H Y.carrier := act
  let L : ComplexManifold := {carrier := H, model := A}
  have hf : FaithfulSMul H Y.carrier := by
    constructor
    intro a b hab
    obtain ⟨g,rfl⟩ := sur a
    obtain ⟨k,rfl⟩ := sur b
    change (g : G.carrier ⧸ N) = (k : G.carrier ⧸ N)
    rw [QuotientGroup.eq]
    change ∀ y : Y.carrier, (g⁻¹ * k) • y = y
    intro y
    have e : g • y = k • y := (he g y).symm.trans ((hab y).trans (he k y))
    rw [mul_smul, ← e, inv_smul_smul]
  refine ⟨{
    H := L, grp := inferInstanceAs (Group H), act := act, faithful := hf,
    q := q, onto := sur, on_fiber := he, hol := unary.mp hq,
    local_sections := ?_, mul_hol := binary.mp ops.1, inv_hol := unary.mp ops.2,
    action := binary.mp hact}⟩
  intro g
  obtain ⟨U,s,hU,hg,e,w⟩ := sec g
  exact ⟨U,s,hU,hg,e,fun z hz => ⟨(w z hz).1,(centered z).mpr (w z hz).2⟩⟩

theorem EffectiveGroup.kernel (D : EffectiveGroup G Y) (g : G.carrier) :
    D.q g = 1 ↔ ∀ y : Y.carrier, g • y = y := by
  constructor
  · intro e y
    rw [← D.on_fiber, e, one_smul]
  · intro he
    exact eq_of_smul_eq_smul (α := Y.carrier) fun y =>
      (D.on_fiber g y).trans ((he y).trans (one_smul D.H.carrier y).symm)

end Group

end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
end
