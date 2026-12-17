import ComplexFiberBundle.Geometry.HodgeVariation.RelativeSignedEnergy
import ComplexFiberBundle.Geometry.Energy.CoarseHorizontal

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction


open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy

variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ, Z) ∞ G]
  {K : CompactForm Z G}
variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : M × W → ℝ} {s₀ : M} {μ : BaseTangent j → M}
  {i : M →L[ℝ] M} {a : W → W →L[ℝ] W}
  {c : HitchinConnection P D}


universe u
variable {S : ComplexManifold.{u}} {Drel : HiggsMorphisms.Object S}
  {x : Drel.total.carrier}

namespace Coordinates
variable (d : Coordinates Drel x c) (l : NativeLift Drel x)


omit [T2Space X] [CompactSpace X] in
theorem pullback (b : S.model) (w : SemiharmonicTangent c)
    (hw : tangentProjection c w = d.base b) :
    ∃! v : Drel.total.model,
      TangentSequence.projection (E := Drel.total.model) (B := S.model) Drel.projection x v = b ∧
      d.total v = w := by
  let p := TangentSequence.projection (E := Drel.total.model) (B := S.model) Drel.projection x
  obtain ⟨v,hv⟩ : ∃ v : Drel.total.model, p v = b := Drel.submersive x b
  let u : LinearMap.ker (tangentProjection c) := ⟨w - d.total v, by
    rw [LinearMap.mem_ker,map_sub,d.map_base,hw]
    change d.base b - d.base (p v) = 0
    rw [hv,sub_self]⟩
  obtain ⟨a,ha⟩ := d.vertical.surjective u
  have y₀ : p ((show Drel.total.model from a.val) + v) = b := by
    erw [map_add,a.property,zero_add,hv]
  have y₁ : d.total ((show Drel.total.model from a.val) + v) = w := by
    erw [map_add,d.restrict,ha]
    exact sub_add_cancel _ _
  refine ⟨(show Drel.total.model from a.val)+v,⟨y₀,y₁⟩,?_⟩
  rintro z ⟨hz,h⟩
  let δ : NativeVertical Drel x := ⟨z-((show Drel.total.model from a.val)+v), by
    change p (z-((show Drel.total.model from a.val)+v)) = 0
    erw [map_sub,y₀,hz,sub_self]⟩
  have eq : d.vertical δ = 0 := by
    apply Subtype.ext
    rw [← d.restrict]
    change d.total (z-((show Drel.total.model from a.val)+v)) = 0
    erw [map_sub,h,y₁,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val
    (d.vertical.injective (eq.trans (map_zero _).symm)))

variable [ConnectedSpace X] (k : ProductCoordinates c M W)

theorem exists_stationary (hs : ∀ b, signedDifferential c (k.lift b) = 0) :
    ∃! l : NativeLift Drel x, d.Stationary l := by
  have h (b : S.model) := d.pullback b _ (k.lift_proj (d.base b))
  let r := fun b : S.model => (h b).exists.choose
  have hb (b : S.model) := (h b).exists.choose_spec
  let p := TangentSequence.projection (E := Drel.total.model) (B := S.model) Drel.projection x
  have h₀ (b : S.model) : p (r b) = b := (hb b).1
  have h₁ (b : S.model) : d.total (r b) = k.lift (d.base b) := (hb b).2
  let T : S.model →ₗ[ℝ] Drel.total.model := {
    toFun := r
    map_add' := by
      intro v w
      apply (h _).unique (hb _)
      constructor
      · change p (r v + r w) = _
        erw [map_add,h₀,h₀]
        rfl
      · rw [map_add,h₁,h₁,map_add,map_add]
    map_smul' := by
      intro t v
      apply (h _).unique (hb _)
      constructor
      · change (p.restrictScalars ℝ) (t • r v) = _
        erw [map_smul]
        exact congrArg (t • ·) (h₀ v)
      · change (d.total.restrictScalars ℝ) (t • r v) =
          k.lift ((d.base.restrictScalars ℝ) (t • v))
        rw [map_smul,map_smul,map_smul]
        exact congrArg (t • ·) (h₁ v) }
  let L₀ : NativeLift Drel x := ⟨T,h₀⟩
  have sl : d.Stationary L₀ := by
    intro b
    change signedDifferential c (d.total (r b)) = 0
    rw [h₁,hs]
  exact ⟨L₀,sl,d.stationary_unique L₀ sl⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
