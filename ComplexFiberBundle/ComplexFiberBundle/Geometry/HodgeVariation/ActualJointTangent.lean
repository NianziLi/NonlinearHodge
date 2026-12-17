import ComplexFiberBundle.Geometry.HodgeVariation.ActualBranchVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.ModelBranchTangent
import ComplexFiberBundle.Geometry.HodgeVariation.QuotientBranchReading

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.ProductChart OrbitDefect.Unramified
open OrbitDefect.JointReal
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates

variable {R : RadialCoordinates A genus L s} (ss : SemisimpleGroup G)
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    {H : R.actual ss ≃ Part L A R.N.domain}
    {s₀ : S} {N : MarkedNeighborhood A s₀}
    {C : GeometricChart (R.actualPlots ss)} {x : C.D.Pts}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts} {r : S}
    {δ : bundleLabels A genus L s ss} {B : GeometricChart (R.relativeBranch ss c δ)}
    {b : B.D.Pts} {z : Coord C.D.dim → Coord B.D.dim}

variable {X₀ ι : Type*} [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {j : CurveAtlas X₀ ι} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    {J : AdjointFrames j 𝔤} {Q : HiggsData J} {D₀ : PrincipalJet J}
    {M₀ : HitchinConnection Q D₀}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual relative chart, re-expressed on its bundle component, maps
to the marked slice by a holomorphic germ. Its differential gives the
joint semiharmonic reading and is an isomorphism on the vertical tangent. -/
theorem Compatible.joint_reading (hc : R.Compatible c)
    (k : ProductGerm H (flatProduct N L).product C x D d₀ r)
    (hp : ∀ y, (H y).val.val.1 = R.projection ss y)
    (hr : r = R.projection ss (C.c x))
    (hz : z x.val = b.val) (dz : AnalyticAt ℂ z x.val)
    (iz : Function.Bijective (fderiv ℂ z x.val))
    (he : ∀ᶠ t in 𝓝 x.val, z t ∈ B.D.region ∧
      hc.toMarked ss (coord C x t) = Sigma.mk δ (coord B b (z t))) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    let f₀ := Representatives.forget hg c P
    let e₀ := Representatives.branchEquiv hg c R.φ α P
    ∀ (O : FiniteSlices (Representatives.ambient hg c P)),
      Representatives.RelativeCharts hg c R.φ α P R.M →
      Representatives.MarkedCharts hg c P R.T O →
      Representatives.SliceFamilies hg c P O R.T →
      ∀ i : O.I, O.label i 0 = f₀ (e₀ (B.c b)).val.1 →
      ∀ (σ : Coord (O.d i) → E) (t : O.TangentData i Sigma.fst R.T M₀ σ),
      ∃ (F : Coord C.D.dim → Coord (O.d i)) (τ : k.JointReading M₀),
        F x.val = 0 ∧ AnalyticAt ℂ F x.val ∧
        (∀ v, τ.total v = t.d (fderiv ℂ F x.val v)) ∧
        ∀ᶠ u in 𝓝 x.val, ∃ v, hc.toMarked ss (coord C x u) = Sigma.mk δ v ∧
          F u ∈ O.U i ∧ O.label i (F u) = f₀ (e₀ v).val.1 := by
  let _ := R.top
  intro _ hg α P f₀ e₀ O hs h hw i hy σ t
  obtain ⟨π,ξ,base,hπ,hξ,dξ,hlabel,hbase,V,hV⟩ :=
    Representatives.branch_tangent hg c R.φ α P O R.classified hs h hw B b hy t
  obtain ⟨T,hT⟩ := hc.branch_velocity ss k hp hr hz dz he hπ
  obtain ⟨τ,hτ,_⟩ := k.joint_of_branch z hz dz.differentiableAt iz π ξ
    dξ.differentiableAt t.d base hbase V hV T hT
  have tz : Tendsto z (𝓝 x.val) (𝓝 b.val) := by rw [← hz]; exact dz.continuousAt
  have dξ' : AnalyticAt ℂ ξ (z x.val) := by rw [hz]; exact dξ
  refine ⟨ξ ∘ z,τ,by rw [Function.comp_apply,hz,hξ],dξ'.comp dz,hτ,?_⟩
  filter_upwards [he,tz.eventually hlabel] with u hu hu'
  exact ⟨coord B b (z u),hu.2,hu'⟩

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
