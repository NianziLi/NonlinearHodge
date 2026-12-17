import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicBetaTransition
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

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)

variable {m n : ℕ}

def complexDerivative (q : Coord m →L[ℝ] Coord n) :
    Coord m →L[ℝ] Coord n :=
  (Real.sqrt 2)⁻¹ • (q - I • q.comp (I • ContinuousLinearMap.id ℝ (Coord m)))

theorem smooth_complexDerivative {q : Coord d → Coord m →L[ℝ] Coord n}
    {z : Coord d} (hq : ContDiffAt ℝ ∞ q z) :
    ContDiffAt ℝ ∞ (fun x => complexDerivative (q x)) z :=
  (contDiffAt_const (c := (Real.sqrt 2)⁻¹)).smul
    (hq.sub ((contDiffAt_const (c := I)).smul
      (hq.clm_comp (contDiffAt_const (c := I • ContinuousLinearMap.id ℝ (Coord m))))))

def SmoothBeta : Prop :=
  ∃ (fwd : Coord C.D.dim → Coord B.D.dim →L[ℝ] Coord C.D.dim)
    (back : Coord C.D.dim → Coord C.D.dim →L[ℝ] Coord B.D.dim),
    (∀ v, back a.val v = k.betaBack v) ∧
    (∀ w : ↥(verticalTangent B s b), fwd a.val w.val = k.betaForth w) ∧
    ∀ᶠ z in 𝓝 a.val, ContDiffAt ℝ ∞ fwd z ∧ ContDiffAt ℝ ∞ back z ∧
      ∃ (u : C.D.Pts) (w : B.D.Pts)
          (J : ProductGerm H (flatProduct N L).product C u B w (H (C.c u)).val.val.1),
        u.val = z ∧ w.val = (k.Z z).2 ∧
        (∀ v, back z v = J.betaBack v) ∧
        (∀ y : ↥(verticalTangent B s w), fwd z y.val = J.betaForth y) ∧
        ∀ {C' : GeometricChart plots} {u' : C'.D.Pts}
          {B' : QuotientChart L (curveCoordinates A)} {w' : B'.D.Pts}
          (J' : ProductGerm H (flatProduct N L).product C' u' B' w' (H (C.c u)).val.val.1)
          (hc : C.c u = C'.c u'),
          (∀ v, fderiv ℂ (B.transition B') w.val (back z v) =
            J'.betaBack (fderiv ℂ (C.transition C') z v)) ∧
          ∀ y : ↥(verticalTangent B s w),
            fderiv ℂ (C.transition C') z (fwd z y.val) =
              J'.betaForth (J.fiberTransition J' hc y)

private theorem first_id (a : C.D.Pts) (v : Coord C.D.dim) :
    fderiv ℂ (C.transition C) a.val v = v := by
  have h : C.transition C =ᶠ[𝓝 a.val] id := by
    filter_upwards [C.openD.mem_nhds a.property] with w hw
    exact C.transition_apply C ⟨w,hw⟩ ⟨w,hw⟩ rfl
  rw [h.fderiv_eq,fderiv_id]
  rfl

theorem fiberTransition_self
    (J : ProductGerm H (flatProduct N L).product C a B b r)
    (hr : ParamStable plots) (v : ↥(verticalTangent B s b)) :
    k.fiberTransition J rfl v = v := by
  apply Subtype.ext
  rw [fiberTransition_apply]
  have h := k.velocity_change k hr rfl (k.E.symm (0,v))
  rw [first_id,k.E.apply_symm_apply] at h
  exact h.symm

theorem betaForth_at {Q : Coord m × Coord B.D.dim →L[ℝ] Coord C.D.dim}
    (hl : ∀ v : ↥(HolProduct.velocities B s b), k.E.symm (0,v) = Q (0,v.val))
    (v : ↥(verticalTangent B s b)) :
    complexDerivative (Q.comp (ContinuousLinearMap.inr ℝ (Coord m) (Coord B.D.dim))) v.val =
      k.betaForth v := by
  simp only [betaForth,linearPart]
  erw [hl,hl]
  rfl

theorem betaBack_at {Q : Coord C.D.dim →L[ℝ] Coord m × Coord B.D.dim}
    (hd : ∀ v, (k.E v).2.val = (Q v).2) (v : Coord C.D.dim) :
    complexDerivative ((ContinuousLinearMap.snd ℝ (Coord m) (Coord B.D.dim)).comp Q) v =
      k.betaBack v := by
  simp only [betaBack,linearPart]
  rw [hd,hd]
  rfl

variable [T2Space G] [ConnectedSpace G]

theorem smooth_beta
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (ss : SemisimpleGroup G) (hs : SmoothInCharts H plots)
    (hbase : (H (C.c a)).val.val.1 = r) (hr : ParamStable plots) :
    k.SmoothBeta := by
  subst r
  obtain ⟨P,hP⟩ := k.recenter_inverse genus ss hs rfl
  let U₀ := ContinuousLinearMap.inr ℝ (Coord (A.baseDimension (H (C.c a)).val.val.1)) (Coord B.D.dim)
  let W₀ := ContinuousLinearMap.snd ℝ (Coord (A.baseDimension (H (C.c a)).val.val.1)) (Coord B.D.dim)
  let fwd := fun z => complexDerivative ((P z).comp U₀)
  let back := fun z => complexDerivative (W₀.comp (fderiv ℝ k.Z z))
  refine ⟨fwd,back,?_,?_,?_⟩
  · exact k.betaBack_at (Q := fderiv ℝ k.Z a.val) (fun v => by rw [k.velocity])
  · obtain ⟨u,w,J,hu,hw,_,_,_,hl⟩ := hP.self_of_nhds
    have eq : u = a := Subtype.ext hu
    subst u
    have ew : w = b := Subtype.ext (hw.trans (congrArg Prod.snd k.zero))
    subst w
    intro v
    have he := J.betaForth_change k hr rfl v
    rw [J.fiberTransition_self k hr,first_id] at he
    exact (J.betaForth_at hl v).trans he.symm
  · filter_upwards [hP] with z hz
    obtain ⟨u,w,J,hu,hw,hz,hq,hd,hl⟩ := hz
    have hf : ContDiffAt ℝ ∞ fwd z :=
      smooth_complexDerivative (hq.clm_comp (contDiffAt_const (c := U₀)))
    have hb : ContDiffAt ℝ ∞ back z :=
      smooth_complexDerivative ((contDiffAt_const (c := W₀)).clm_comp (hz.fderiv_right (by simp)))
    refine ⟨hf,hb,u,w,J,hu,hw,J.betaBack_at hd,J.betaForth_at hl,?_⟩
    intro C' u' B' w' J' he
    subst z
    exact ⟨fun v => (congrArg (fderiv ℂ (B.transition B') w.val) (J.betaBack_at hd v)).trans
      (J.betaBack_change J' hr he v).symm,fun y =>
      (congrArg (fderiv ℂ (C.transition C') u.val) (J.betaForth_at hl y)).trans
        (J.betaForth_change J' hr he y).symm⟩

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
