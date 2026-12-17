import ComplexFiberBundle.Geometry.HodgeVariation.ModelBranchComparison
import ComplexFiberBundle.Geometry.HodgeVariation.SliceComparisonDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
open DeRhamCharts Marked JointReal Unramified LinearizedHodge

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (P : Model.{u,v,w} D H)

variable (O : FiniteSlices (ambient hg c P))
    {X ι₀ L : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι₀} {J : AdjointFrames j L} {P₀ : HiggsData J} {D₀ : PrincipalJet J}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {i : O.I} {M₀ : HitchinConnection P₀ D₀} {σ : Coord (O.d i) → E}

/-- Evaluate the differential of the branch comparison through the
finite slice at the actual image of the chosen relative quotient point. -/
theorem branch_tangent (hφ : ComplexBase.Hol M N φ)
    (hs : RelativeCharts hg c φ a P M)
    (h : MarkedCharts hg c P N O) (hw : SliceFamilies hg c P O N)
    (C : GeometricChart (relative hg c φ a P M)) (x : C.D.Pts)
    (hy : O.label i 0 = forget hg c P (branchEquiv hg c φ a P (C.c x)).val.1)
    (t : O.TangentData i Sigma.fst N M₀ σ) :
    ∃ (π : Coord C.D.dim → Coord (M.dim (C.c x).1))
      (ξ : Coord C.D.dim → Coord (O.d i))
      (base : Coord (M.dim (C.c x).1) →ₗ[ℂ] BaseTangent j),
      ProjectionAt Sigma.fst M C x π ∧ ξ x.val = 0 ∧ AnalyticAt ℂ ξ x.val ∧
      (∀ᶠ z in 𝓝 x.val, ξ z ∈ O.U i ∧ O.label i (ξ z) =
        forget hg c P (branchEquiv hg c φ a P (coord C x z)).val.1) ∧
      (∀ v, tangentProjection M₀ (t.d (fderiv ℂ ξ x.val v)) = base (fderiv ℂ π x.val v)) ∧
      ∃ V : LinearMap.ker (fderiv ℂ π x.val).toLinearMap ≃ₗ[ℂ] LinearMap.ker (tangentProjection M₀),
        ∀ v, (V v).val = t.d (fderiv ℂ ξ x.val v.val) := by
  refine t.comparison (hw i).1 (forget_injective hg c P) h.op
    (relative_fibration hg c φ a P hs) (marked_fibration hg c P O h hw)
    hφ (branchEquiv hg c φ a P) (fun _ => rfl) (marked_vertical hg c φ a P O hs h) ?_ C x hy
  intro R b hy hu
  exact (saturate_subplots _ _).mpr (marked_inverse hg c φ a P O hφ h hw R b
    ((saturate_subplots _ _).mp hy) hu)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
