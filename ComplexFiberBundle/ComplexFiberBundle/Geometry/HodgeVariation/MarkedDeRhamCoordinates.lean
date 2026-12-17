import ComplexFiberBundle.Geometry.HodgeVariation.QuotientReadout
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicLevelChart

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}




variable [T2Space G] [ConnectedSpace G]

/-- Coordinates in a fixed marked de Rham fiber cut out in the true
quotient chart by the holomorphic base projection. -/
structure FiberCoordinates (B : QuotientChart L (curveCoordinates A)) (s : S)
    (b : B.D.Pts) where
  n : ℕ
  ψ : Coord n → Coord B.D.dim
  inv : Coord B.D.dim → Coord n
  h : AnalyticAt ℂ ψ 0
  hi : AnalyticAt ℂ inv b.val
  center : ψ 0 = b.val
  inverse : ∀ᶠ z in 𝓝 0, inv (ψ z) = z
  image : ∀ᶠ z in 𝓝 0, ∃ (w : B.D.Pts), ψ z = w.val ∧ (B.c w).1 = s
  onto : ∀ᶠ w in 𝓝 b, (B.c w).1 = s → ψ (inv w.val) = w.val
  regular : Function.Injective (fderiv ℂ ψ 0)
  tangent : ∀ x, x ∈ verticalTangent B s b ↔ ∃ y, fderiv ℂ ψ 0 y = x

include k in
theorem has_fiber_coordinates
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) :
    Nonempty (FiberCoordinates B s b) := by
  have he : (B.c b).1 = s := by
    have h := (congrArg (fun x => x.val.1) k.center).symm
    exact h.trans ((flatProduct N L).τ ⟨_,k.mem⟩).2.property
  obtain ⟨h₀,h₁,h₂⟩ := projection_regular B b he
  obtain ⟨j,hj⟩ := projection_split genus hsemi B b he
  have ha : AnalyticAt ℂ (projectionIn B s) b.val := by
    obtain ⟨V,hv,ho,hb⟩ := mem_nhds_iff.mp h₁
    exact MultiComplexRegularity.differentiableOn_analyticOnNhd ho
      (show DifferentiableOn ℂ (projectionIn B s) V from fun w hw =>
        (show DifferentiableAt ℂ _ w from hv hw).differentiableWithinAt) _ hb
  obtain ⟨n,u,v,hu,_,au,av,heq,hh,hi,ht⟩ :=
    OrbitDefect.Unramified.level_chart ha (fun w => ⟨j w,hj w⟩)
  refine ⟨⟨n,u,v,au,av,hu,heq.mono (fun _ h => h.1),?_,?_,hi,ht⟩⟩
  · have hb := B.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h₂
    have hu₀ : Tendsto u (𝓝 0) (𝓝 b.val) := by
      rw [← hu]; exact au.continuousAt
    filter_upwards [heq,hu₀.eventually hb] with z hz ht
    obtain ⟨w,hw,hw'⟩ := ht
    refine ⟨w,hw'.symm,hw.mpr ?_⟩
    exact (congrArg (projectionIn B s) hw').trans (hz.2.trans h₀)
  · filter_upwards [h₂,continuous_subtype_val.continuousAt.eventually hh] with w hw hw'
    exact fun h => hw' ((hw.mp h).trans h₀.symm)

namespace FiberCoordinates
omit [T2Space G] [ConnectedSpace G]
variable (g : FiberCoordinates B s b)

def point (z : Coord g.n) : FiberSpace L (curveCoordinates A) s := by
  classical
  by_cases h : ∃ w : B.D.Pts, g.ψ z = w.val ∧ (B.c w).1 = s
  · exact ⟨chartPoint B h.choose,h.choose_spec.2⟩
  · exact ⟨chartPoint B g.image.self_of_nhds.choose,g.image.self_of_nhds.choose_spec.2⟩

def value (z : Coord g.n) := flatValue (g.point z)

theorem value_spec :
    ∀ᶠ z in 𝓝 0, ∃ (w : B.D.Pts) (hv : (chartPoint B w).val.1 = s),
      g.ψ z = w.val ∧ g.value z = flatValue (L := L) (A := A) ⟨chartPoint B w,hv⟩ := by
  filter_upwards [g.image] with z hz
  refine ⟨hz.choose,hz.choose_spec.2,hz.choose_spec.1,?_⟩
  simp only [value,point,dite_eq_left hz]

theorem value_injective : ∃ U ∈ 𝓝 (0 : Coord g.n), Set.InjOn g.value U := by
  let U := {z | g.inv (g.ψ z) = z ∧ ∃ (w : B.D.Pts) (hv : (chartPoint B w).val.1 = s),
      g.ψ z = w.val ∧ g.value z = flatValue (L := L) (A := A) ⟨chartPoint B w,hv⟩}
  refine ⟨U,inter_mem g.inverse g.value_spec,?_⟩
  rintro z ⟨hz,w,hw,ew,h₁⟩ v ⟨hv,t,ht,et,h₂⟩ he
  have h := flatValue_injective (h₁.symm.trans (he.trans h₂))
  have e : w = t := B.inj (congrArg (fun p => p.val.val) h)
  rw [← hz,← hv,ew,et,e]

end FiberCoordinates
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
