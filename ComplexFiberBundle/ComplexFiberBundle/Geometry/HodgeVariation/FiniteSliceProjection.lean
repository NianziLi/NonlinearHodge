import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSliceStabilizer
import ComplexFiberBundle.Geometry.HodgeVariation.CompletedGaugeRange
noncomputable section

open Complex LieAlgebra Set Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

open ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices

open Unramified Marked.FamilyParam LinearizedHodge
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {A : ι → ℂ → Module.End ℂ L}



variable [T2Space X] [CompactSpace X] (M : HitchinConnection P D)


variable {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : FiniteSlices Y) (i : O.I)
    (d : Coord (O.d i) ≃ₗ[ℂ] SemiharmonicTangent M)
    (σ : Coord (O.d i) → E) (r : E →ₗ[ℂ] JointArray ι L)


variable {B : Type*} [TopologicalSpace B] (p : Y → B) (N : ComplexBase B)

/-- The base-coordinate expression with respect to the actual label
and the chart centered at its image. -/
def baseExpression : Coord (O.d i) → Coord (N.dim (p (O.label i 0))) :=
  fun z => N.c (p (O.label i 0)) (p (O.label i z))

theorem base_analytic (hp : N.plots (O.dom i) (p ∘ O.w i)) :
    AnalyticAt ℂ (O.baseExpression i p N) 0 := by
  let b := p (O.label i 0)
  obtain ⟨f,hf,he⟩ := hp.2 (O.center i) b (N.mem b)
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hf
  have hh : AnalyticAt ℂ f 0 :=
    differentiableOn_analyticOnNhd ho (fun x hx => (hU hx).differentiableWithinAt) _ hm
  apply hh.congr
  have hn : Subtype.val '' {y : (O.dom i).Pts | f y.val = N.c b (p (O.w i y))} ∈ 𝓝 0 :=
    (O.op i).isOpenMap_subtype_val.image_mem_nhds he
  filter_upwards [hn] with z hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact hx

theorem base_invariant (g : (O.chart i).Γ) :
    ∀ᶠ z in 𝓝 (0 : Coord (O.d i)),
      O.baseExpression i p N ((O.chart i).actionMap g z) = O.baseExpression i p N z := by
  filter_upwards [(O.op i).mem_nhds (O.zero i)] with z hz
  let y : (O.dom i).Pts := ⟨z,hz⟩
  have h : (O.chart i).w y = (O.chart i).w ((O.chart i).act g y) :=
    ((O.chart i).orbits _ _).mpr ⟨g,rfl⟩
  change O.baseExpression i p N ((O.chart i).actionMap g y.val) = _
  rw [(O.chart i).actionMap_apply g y]
  exact congrArg (fun v => N.c (p (O.label i 0)) (p v)) h.symm

theorem base_level (hp : N.plots (O.dom i) (p ∘ O.w i)) :
    ∀ᶠ x in 𝓝 (O.center i), (O.chart i).w x ∈
      range (Subtype.val : {y // p y = p (O.label i 0)} → Y) ↔
      O.baseExpression i p N x.val = O.baseExpression i p N 0 := by
  let b := p (O.label i 0)
  have hm : ∀ᶠ x in 𝓝 (O.center i), p (O.w i x) ∈ (N.c b).source :=
    hp.1.continuousAt.eventually ((N.c b).open_source.mem_nhds (N.mem b))
  filter_upwards [hm] with x hx
  constructor
  · rintro ⟨y,hy⟩
    exact congrArg (N.c b) ((congrArg p hy.symm).trans y.property)
  · intro he
    exact ⟨⟨_,(N.c b).injOn hx (N.mem b) he⟩,rfl⟩

omit [TopologicalSpace B] in
theorem fiber_stable (b : B) :
    ParamStable (inducedPlots O.maps (Subtype.val : {y // p y = b} → Y)) := by
  intro T Q q k hq hk
  exact O.stable T Q (fun x => (q x).val) k hq hk

/-- The quotient map is locally one-to-one at a smooth point of the
fiber, for a holomorphic projection with surjective differential. -/
theorem inj_of_smooth_fiber
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hs : Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0))
    (hA : ∀ g, NoReflection (fderiv ℂ ((O.chart i).actionMap g) 0))
    (good : ∃ C : GeometricChart (inducedPlots O.maps
      (Subtype.val : {y // p y = p (O.label i 0)} → Y)), ⟨O.label i 0,rfl⟩ ∈ range C.c) :
    ∃ W ∈ 𝓝 (O.center i), InjOn (O.chart i).w W :=
  (O.chart i).smooth_level (O.center i) O.stable
    (Subtype.val : {y // p y = p (O.label i 0)} → Y) Subtype.val_injective
    (fun _ _ => Iff.rfl) (O.fiber_stable p _) (O.fix i) (O.base_analytic i p N hp)
    (O.base_level i p N hp) (O.base_invariant i p N) hs hA rfl good

theorem projection_onto (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (k : Coord (N.dim (p (O.label i 0))) ≃ₗ[ℂ] BaseTangent j)
    (hk : ∀ x, k (fderiv ℂ (O.baseExpression i p N) 0 x) = tangentProjection M (d x)) :
    Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0) := by
  intro y
  obtain ⟨v,hv⟩ := FramedJet.Coordinates.tangent_projection_onto M hst (k y)
  obtain ⟨x,rfl⟩ := d.surjective v
  exact ⟨x,k.injective ((hk x).trans hv)⟩


/-- Each parameter action comes from a germ on the configuration space.
Its differential on tangent directions is read in adjoint frames. -/
def EquivariantAtCenter (P : HiggsData J) : Prop :=
  ∀ g : (O.chart i).Γ, ∃ (a : E → E) (C : ι → ℂ → Module.End ℂ L),
    DifferentiableAt ℝ a (σ 0) ∧
    (σ ∘ (O.chart i).actionMap g =ᶠ[𝓝 0] a ∘ σ) ∧
    MetricStabilizer P C ∧
    ∀ x, FrameChange j C (r (fderiv ℝ σ 0 x))
      (r (fderiv ℝ a (σ 0) (fderiv ℝ σ 0 x)))

theorem no_reflections
    (hσ : DifferentiableAt ℝ σ 0) (hd : SliceDifferential M d σ r)
    (he : O.EquivariantAtCenter i σ r P) (g : (O.chart i).Γ) :
    NoReflection (fderiv ℂ ((O.chart i).actionMap g) 0) := by
  obtain ⟨a,C,ha,hg,hC,hF⟩ := he g
  exact O.fderiv_no_reflection M i d σ r g hσ hd ha hg hC hF

variable {V : Type*} (f : V → Y)

omit [TopologicalSpace B] in
theorem pullback_stable : ParamStable (inducedPlots O.maps f) := by
  intro T Q q k hq hk
  exact O.stable T Q (f ∘ q) k hq hk


theorem local_inj_of_submersion
    (hσ : DifferentiableAt ℝ σ 0) (hd : SliceDifferential M d σ r)
    (he : O.EquivariantAtCenter i σ r P)
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hs : Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0))
    (hi : Function.Injective f) (hf : ∀ y, y ∈ range f ↔ p y = p (O.label i 0))
    {v : V} (hv : f v = O.label i 0)
    (good : RegularPoint (Saturated (inducedPlots O.maps f)) v) :
    ∃ W ∈ 𝓝 (O.center i), InjOn (O.chart i).w W := by
  have hl : ∀ᶠ x in 𝓝 (O.center i), (O.chart i).w x ∈ range f ↔
      O.baseExpression i p N x.val = O.baseExpression i p N 0 := by
    filter_upwards [O.base_level i p N hp] with x hx
    rw [hf,← hx]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,hy⟩; rw [← hy]; exact y.property⟩
  have ht := O.pullback_stable f
  exact (O.chart i).smooth_level (O.center i) O.stable f hi
    (fun _ _ => Iff.rfl) ht (O.fix i) (O.base_analytic i p N hp) hl
    (O.base_invariant i p N) hs (O.no_reflections M i d σ r hσ hd he) hv
    ((geometricChart_iff_regular ht _).mpr good)


/-- An equivariant complex slice is locally injective above a smooth
point of the fiber. The base differential is surjective by the
semiharmonic projection; the stabilizer cannot act by reflections. -/
theorem local_inj_at_regular_fiber
    (hσ : DifferentiableAt ℝ σ 0) (hd : SliceDifferential M d σ r)
    (he : O.EquivariantAtCenter i σ r P)
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (k : Coord (N.dim (p (O.label i 0))) ≃ₗ[ℂ] BaseTangent j)
    (hk : ∀ x, k (fderiv ℂ (O.baseExpression i p N) 0 x) = tangentProjection M (d x))
    (hi : Function.Injective f) (hf : ∀ y, y ∈ range f ↔ p y = p (O.label i 0))
    {v : V} (hv : f v = O.label i 0)
    (good : RegularPoint (Saturated (inducedPlots O.maps f)) v) :
    Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0) ∧
    ∃ W ∈ 𝓝 (O.center i), InjOn (O.chart i).w W := by
  have hs := O.projection_onto M i d p N hst k hk
  exact ⟨hs,O.local_inj_of_submersion M i d σ r p N f hσ hd he hp hs hi hf hv good⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
