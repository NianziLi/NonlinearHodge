import ComplexFiberBundle.Geometry.HodgeVariation.AmbientGeometricChart
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSliceTangent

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

private theorem coordinate_copy (N : ComplexBase B) {b c : B} (h : b = c) :
    ∃ e : Coord (N.dim b) ≃L[ℂ] Coord (N.dim c), ∀ z, e (N.c b z) = N.c c z := by
  subst b
  exact ⟨ContinuousLinearEquiv.refl ℂ _,fun _ => rfl⟩

variable [CompactSpace X] [T2Space X] {Z : Type*} {f : Z → Y}

/-- Read the inverse to the actual slice on the smooth quotient. The base
derivative is kept in the chart of the quotient's given projection. -/
theorem TangentData.chart_derivative (t : O.TangentData i p N M σ)
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hi : Function.Injective f) (ho : PlotOpen O.maps (range f))
    {C : GeometricChart (inducedPlots (Saturated O.maps) f)} {y : C.D.Pts}
    {Q : Coord C.D.dim → Coord (N.dim ((p ∘ f) (C.c y)))}
    (hy : O.label i 0 = f (C.c y)) (hq : ProjectionAt (p ∘ f) N C y Q) :
    ∃ (b : Coord C.D.dim → Coord (O.d i))
      (V : Coord C.D.dim ≃ₗ[ℂ] Coord (O.d i))
      (K : Coord (N.dim ((p ∘ f) (C.c y))) ≃ₗ[ℂ] BaseTangent j),
      b y.val = 0 ∧ AnalyticAt ℂ b y.val ∧
      (∀ v, V v = fderiv ℂ b y.val v) ∧
      (∀ᶠ z in 𝓝 y.val, b z ∈ O.U i ∧ O.label i (b z) = f (coord C y z)) ∧
      ∀ v, tangentProjection M (t.d (V v)) = K (fderiv ℂ Q y.val v) := by
  let C₀ := ambient_chart O.stable hi ho C
  have hn : ∀ g : (O.chart i).Γ, (O.chart i).act g (O.center i) = O.center i →
      NoReflection (fderiv ℂ ((O.chart i).actionMap g) 0) :=
    fun g _ => O.no_reflections M i t.d σ t.r t.hσ t.hd t.he g
  obtain ⟨_,b,D,_,hb,_,db,_,hb',_,hnear⟩ :=
    (O.chart i).unramified_comparison C₀ O.stable (O.center i) y hy hn
  change b y.val = 0 at hb
  have hb₀ : ∀ᶠ z in 𝓝 y.val, b z ∈ O.U i ∧ O.label i (b z) = f (coord C y z) := by
    filter_upwards [hnear] with z hz
    obtain ⟨v,u,hv,hu,he⟩ := hz.2
    change O.label i v.val = f (C.c u) at he
    refine ⟨hv ▸ v.property,?_⟩
    have eu : ret y z = u := by rw [← hu]; exact ret_val _ _
    change O.label i (b z) = f (C.c (ret y z))
    rw [eu,← hv,he]
  obtain ⟨e,he⟩ := coordinate_copy N (congrArg p hy.symm)
  have hh : O.baseExpression i p N ∘ b =ᶠ[𝓝 y.val] e ∘ Q := by
    filter_upwards [hb₀,hq.near] with z hz hm
    change N.c _ (p (O.label i (b z))) = e (Q z)
    rw [hz.2,hm.2.2]
    exact (he _).symm
  have ha : HasFDerivAt (O.baseExpression i p N)
      (fderiv ℂ (O.baseExpression i p N) 0) (b y.val) := by
    rw [hb]
    exact (O.base_analytic i p N hp).differentiableAt.hasFDerivAt
  have heq := (ha.comp y.val hb').unique
    ((e.toContinuousLinearMap.hasFDerivAt.comp y.val
      hq.1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hh)
  refine ⟨b,D.symm.toLinearEquiv,e.toLinearEquiv.trans t.k,hb,db,?_,hb₀,?_⟩
  · intro v
    exact congrArg (fun T => T v) hb'.fderiv.symm
  · intro v
    rw [← t.hk]
    exact congrArg t.k (congrArg (fun T => T v) heq)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
