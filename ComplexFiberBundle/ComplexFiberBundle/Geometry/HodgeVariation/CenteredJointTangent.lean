import ComplexFiberBundle.Geometry.HodgeVariation.ModelCenterComparison
import ComplexFiberBundle.Geometry.HodgeVariation.ActualJointTangent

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
theorem center_branch_tangent (hφ : ComplexBase.Hol M N φ)
    (hs : RelativeCharts hg c φ a P M)
    (h : CenterCharts hg c P O N)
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
  refine t.comparison (marked_base hg c P O h i) (forget_injective hg c P) (marked_charts hg c P O h).op
    (relative_fibration hg c φ a P hs) (centered_fibration hg c P O h)
    hφ (branchEquiv hg c φ a P) (fun _ => rfl) (marked_vertical hg c φ a P O hs (marked_charts hg c P O h)) ?_ C x hy
  intro R b hy hu
  exact (saturate_subplots _ _).mpr (centered_inverse hg c φ a P O hφ h R b
    ((saturate_subplots _ _).mp hy) hu)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end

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

universe u v w v₁ v₂ v₃ v₄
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
theorem Compatible.center_joint_reading (hc : R.Compatible c)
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
      Representatives.CenterCharts hg c P O R.T →
      ∀ i : O.I, O.label i 0 = f₀ (e₀ (B.c b)).val.1 →
      ∀ (σ : Coord (O.d i) → E) (t : O.TangentData i Sigma.fst R.T M₀ σ),
      ∃ (F : Coord C.D.dim → Coord (O.d i)) (τ : k.JointReading M₀),
        F x.val = 0 ∧ AnalyticAt ℂ F x.val ∧
        (∀ v, τ.total v = t.d (fderiv ℂ F x.val v)) ∧
        ∀ᶠ u in 𝓝 x, ∃ v, hc.toMarked ss (C.c u) = Sigma.mk δ v ∧
          F u.val ∈ O.U i ∧ O.label i (F u.val) = f₀ (e₀ v).val.1 := by
  let _ := R.top
  intro _ hg α P f₀ e₀ O hs h i hy σ t
  obtain ⟨π,ξ,base,hπ,hξ,dξ,hlabel,hbase,V,hV⟩ :=
    Representatives.center_branch_tangent hg c R.φ α P O R.classified hs h B b hy t
  obtain ⟨T,hT⟩ := hc.branch_velocity ss k hp hr hz dz he hπ
  obtain ⟨τ,hτ,_⟩ := k.joint_of_branch z hz dz.differentiableAt iz π ξ
    dξ.differentiableAt t.d base hbase V hV T hT
  have tz : Tendsto z (𝓝 x.val) (𝓝 b.val) := by rw [← hz]; exact dz.continuousAt
  have dξ' : AnalyticAt ℂ ξ (z x.val) := by rw [hz]; exact dξ
  refine ⟨ξ ∘ z,τ,by rw [Function.comp_apply,hz,hξ],dξ'.comp dz,hτ,?_⟩
  have ht : ContinuousAt (fun u : C.D.Pts => u.val) x := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually he,ht.eventually (tz.eventually hlabel)] with u hu hu'
  refine ⟨coord B b (z u.val),?_,hu'⟩
  simpa only [coord,ret_val] using hu.2

/-- Choose the actual component and the tangent chart supplied by its
centered atlas. No tangent isomorphism of the comparison is an input. -/
theorem Compatible.atlas_joint_reading (hc : R.Compatible c)
    (k : ProductGerm H (flatProduct N L).product C x D d₀ r)
    (hp : ∀ y, (H y).val.val.1 = R.projection ss y)
    (hr : r = R.projection ss (C.c x)) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := fun δ : bundleLabels A genus L s ss => toModel (SmoothModel.rep δ).pr
    ∀ (O : ∀ δ, FiniteSlices (Representatives.ambient hg c (P δ))),
      (∀ δ, Representatives.RelativeCharts hg c R.φ α (P δ) R.M) →
      (∀ δ, Representatives.CenterCharts.{_,_,_,v₁,v₂,v₃,v₄} hg c (P δ) (O δ) R.T) →
      ∃ (δ : bundleLabels A genus L s ss) (i : (O δ).I)
        (t : FiniteSlices.CenterTangent.{_,_,v₁,_,v₂,v₃,v₄} (O δ) i Sigma.fst R.T),
        let _ := t.top
        let _ := t.lr
        let _ := t.la
        let _ := t.fd
        let _ := t.nag
        let _ := t.ns
        ∃ (F : Coord C.D.dim → Coord ((O δ).d i)) (τ : k.JointReading t.M),
          F x.val = 0 ∧ AnalyticAt ℂ F x.val ∧
          (∀ v, τ.total v = t.data.d (fderiv ℂ F x.val v)) ∧
          ∀ᶠ u in 𝓝 x, ∃ v, hc.toMarked ss (C.c u) = Sigma.mk δ v ∧
            F u.val ∈ (O δ).U i ∧ (O δ).label i (F u.val) =
              Representatives.forget hg c (P δ)
                (Representatives.branchEquiv hg c R.φ α (P δ) v).val.1 := by
  let _ := R.top
  intro _ hg α P O hs h
  obtain ⟨δ,B,b,z,hz,dz,iz,he⟩ := hc.branch_chart ss C x
  obtain ⟨i,hy,⟨t⟩⟩ := (h δ).tangent
    (Representatives.branchEquiv hg c R.φ α (P δ) (B.c b)).val.1
  refine ⟨δ,i,t,?_⟩
  let _ := t.top
  let _ := t.compact
  let _ := t.sep
  let _ := t.lr
  let _ := t.la
  let _ := t.fd
  let _ := t.nag
  let _ := t.ns
  exact hc.center_joint_reading ss k hp hr hz dz iz he (O δ) (hs δ) (h δ) i hy t.σ t.data

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
