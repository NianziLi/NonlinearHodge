import ComplexFiberBundle.Geometry.HodgeVariation.ResidualTensor
import ComplexFiberBundle.Geometry.HodgeVariation.ProductLeftInverse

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

variable {T : HolProduct L A s} (k : ProductGerm H T C a B b r)

/-- A local smooth representative on the original total quotient
chart, transforming into the tensor in any overlapping marked charts. -/
def SmoothKS : Prop :=
  ∃ Θ : Coord C.D.dim → Coord C.D.dim →L[ℝ] Coord C.D.dim,
    (∀ v, Θ a.val v = k.ksTensor v) ∧
    ∀ᶠ z in 𝓝 a.val, ContDiffAt ℝ ∞ Θ z ∧
      ∃ (u : C.D.Pts) (w : B.D.Pts) (J₀ : ProductGerm H T C u B w (H (C.c u)).val.val.1),
        u.val = z ∧ w.val = (k.Z z).2 ∧ (∀ v, Θ z v = J₀.ksTensor v) ∧
        ∀ {C' : GeometricChart plots} {u' : C'.D.Pts}
          {B' : QuotientChart L (curveCoordinates A)} {w' : B'.D.Pts}
          (J₁ : ProductGerm H T C' u' B' w' (H (C.c u)).val.val.1),
          C.c u = C'.c u' → ∀ v,
          fderiv ℂ (C.transition C') z (Θ z v) =
            J₁.ksTensor (fderiv ℂ (C.transition C') z v)

private theorem center_identity (a : C.D.Pts) (v : Coord C.D.dim) :
    fderiv ℂ (C.transition C) a.val v = v := by
  have h : C.transition C =ᶠ[𝓝 a.val] id := by
    filter_upwards [C.openD.mem_nhds a.property] with w hw
    exact C.transition_apply C ⟨w,hw⟩ ⟨w,hw⟩ rfl
  rw [h.fderiv_eq,fderiv_id]
  rfl

variable [T2Space G] [ConnectedSpace G]

theorem smooth_ks (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (ss : SemisimpleGroup G) (hs : SmoothInCharts H plots)
    (hbase : (H (C.c a)).val.val.1 = r) (hr : ParamStable plots) :
    k.SmoothKS := by
  subst r
  obtain ⟨P,hP⟩ := k.recenter_inverse genus ss hs rfl
  let Θ := fun z => ksAmbient (fderiv ℝ k.Z z) (P z)
  refine ⟨Θ,?_,?_⟩
  · obtain ⟨u,w,J₀,hu,_,_,_,hd,hl⟩ := hP.self_of_nhds
    have h : u = a := Subtype.ext hu
    subst u
    intro v
    have he := J₀.ksTensor_change k hr rfl v
    rw [center_identity,center_identity] at he
    exact (J₀.ksAmbient_eq hd hl v).trans he
  · filter_upwards [hP] with z hz
    obtain ⟨u,w,J₀,hu,hw,hz,hL,hd,hl⟩ := hz
    have ht (v) : Θ z v = J₀.ksTensor v := J₀.ksAmbient_eq hd hl v
    refine ⟨ksAmbient_smooth (hz.fderiv_right (by simp)) hL,u,w,J₀,hu,hw,ht,?_⟩
    intro C' u' B' w' J₁ he v
    rw [ht,← hu]
    exact J₀.ksTensor_change J₁ hr he v

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
