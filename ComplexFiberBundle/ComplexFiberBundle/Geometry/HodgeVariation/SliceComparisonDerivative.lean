import ComplexFiberBundle.Geometry.HodgeVariation.SliceTangentDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonEquivTangent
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
open Unramified Marked.FamilyParam LinearizedHodge ProductChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : Type*} [TopologicalSpace B]
  {O : FiniteSlices Y} {i : O.I} {p : Y → B} {N : ComplexBase B}
  {M : HitchinConnection P D} {σ : Coord (O.d i) → E}

def kernelTransport {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup E₂] [AddCommGroup F₁] [AddCommGroup F₂]
    [Module ℂ E₁] [Module ℂ E₂] [Module ℂ F₁] [Module ℂ F₂]
    (D₁ : E₁ →ₗ[ℂ] F₁) (D₂ : E₂ →ₗ[ℂ] F₂)
    (a : E₁ ≃ₗ[ℂ] E₂) (b : F₁ ≃ₗ[ℂ] F₂)
    (h : ∀ v, D₂ (a v) = b (D₁ v)) :
    LinearMap.ker D₁ ≃ₗ[ℂ] LinearMap.ker D₂ where
  toFun v := ⟨a v.val,by rw [LinearMap.mem_ker,h,LinearMap.mem_ker.mp v.property,map_zero]⟩
  invFun v := ⟨a.symm v.val,by
    rw [LinearMap.mem_ker]
    apply b.injective
    rw [← h,a.apply_symm_apply,LinearMap.mem_ker.mp v.property,map_zero]⟩
  left_inv v := Subtype.ext (a.symm_apply_apply v.val)
  right_inv v := Subtype.ext (a.apply_symm_apply v.val)
  map_add' v w := Subtype.ext (map_add a v.val w.val)
  map_smul' c v := Subtype.ext (map_smul a c v.val)

variable {Z W U : Type*} [TopologicalSpace U] {f : Z → Y}
    {r : Plots W} {u : W → U} {A : ComplexBase U} {φ : U → B}

variable [CompactSpace X] [T2Space X]

/-- Differential of the genuine comparison into the unramified slice.
The induced map on the two vertical kernels is an isomorphism. -/
theorem TangentData.comparison (t : O.TangentData i p N M σ)
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hi : Function.Injective f) (ho : PlotOpen O.maps (range f))
    (hu : ChartFibration r u A)
    (hq : ChartFibration (inducedPlots (Saturated O.maps) f) (p ∘ f) N)
    (hφ : ComplexBase.Hol A N φ)
    (e : W ≃ {z : Z × U // (p ∘ f) z.1 = φ z.2}) (he : ∀ z, (e z).val.2 = u z)
    (hH : VerticalRead r (inducedPlots (Saturated O.maps) f) u (fun z => (e z).val.1))
    (hG : ∀ (T : Parameter) (b : T.Pts → {z : Z × U // (p ∘ f) z.1 = φ z.2}),
      Saturated (inducedPlots (Saturated O.maps) f) T (fun x => (b x).val.1) →
      A.plots T (fun x => (b x).val.2) →
      Saturated r T (e.symm ∘ b))
    (C : GeometricChart r) (x : C.D.Pts)
    (hy : O.label i 0 = f (e (C.c x)).val.1) :
    ∃ (π : Coord C.D.dim → Coord (A.dim (u (C.c x))))
      (ξ : Coord C.D.dim → Coord (O.d i))
      (base : Coord (A.dim (u (C.c x))) →ₗ[ℂ] BaseTangent j),
      ProjectionAt u A C x π ∧ ξ x.val = 0 ∧ AnalyticAt ℂ ξ x.val ∧
      (∀ᶠ z in 𝓝 x.val, ξ z ∈ O.U i ∧ O.label i (ξ z) = f (e (coord C x z)).val.1) ∧
      (∀ v, tangentProjection M (t.d (fderiv ℂ ξ x.val v)) = base (fderiv ℂ π x.val v)) ∧
      ∃ V : LinearMap.ker (fderiv ℂ π x.val).toLinearMap ≃ₗ[ℂ] LinearMap.ker (tangentProjection M),
        ∀ v, (V v).val = t.d (fderiv ℂ ξ x.val v.val) := by
  obtain ⟨F,y,ey⟩ := hq.atlas (e (C.c x)).val.1
  obtain ⟨π,Q,hπ,hQ,K,hK,dK,eK,hproj,V,hV⟩ :=
    comparison_equiv_tangent hu hq hφ e he hH hG C F x y ey.symm
  obtain ⟨b,T,R,hb,db,hT,eb,hbase⟩ := t.chart_derivative hp hi ho
    (show O.label i 0 = f (F.c y) by rw [ey,hy]) hQ
  let φ₀ := Twist A N φ (u (C.c x)) ((p ∘ f) (F.c y))
  let base := R.toLinearMap.comp (fderiv ℂ φ₀ (π x.val)).toLinearMap
  have db' : AnalyticAt ℂ b (K x.val) := by rw [hK]; exact db
  have tk : Tendsto K (𝓝 x.val) (𝓝 y.val) := by rw [← hK]; exact dK.continuousAt
  have dc (v) : fderiv ℂ (b ∘ K) x.val v = T (fderiv ℂ K x.val v) := by
    rw [fderiv_comp _ db'.differentiableAt dK.differentiableAt,ContinuousLinearMap.comp_apply,hK,hT]
  refine ⟨π,b ∘ K,base,hπ,by rw [Function.comp_apply,hK,hb],db'.comp dK,?_,?_,?_⟩
  · filter_upwards [eK,tk.eventually eb] with z hz hz'
    exact ⟨hz'.1,hz'.2.trans (congrArg f hz.2)⟩
  · intro v
    rw [dc,hbase,hproj]
    rfl
  · let T₀ := T.trans t.d
    let W₀ := kernelTransport (fderiv ℂ Q y.val).toLinearMap (tangentProjection M) T₀ R hbase
    refine ⟨V.trans W₀,?_⟩
    intro v
    change t.d (T (V v).val) = _
    rw [hV,dc]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
