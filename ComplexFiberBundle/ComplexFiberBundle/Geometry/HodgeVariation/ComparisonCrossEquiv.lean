import ComplexFiberBundle.Geometry.HodgeVariation.PatchAgreement
import ComplexFiberBundle.Geometry.HodgeVariation.CrossVelocityDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open OrbitDefect OrbitDefect.BundleTypes SmoothModel Isom
open OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

namespace Relative

variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    (m : Identified ss R) (s t : S)

open ProductGerm

/-- Compatibility of the full velocity and its normalized complex-linear
component on the original overlap of two marked neighborhoods. The
source changes of chart and the de Rham fiber changes are both read
in the indicated quotient coordinates. -/
theorem comparison_cross_equiv (hl : BranchFamilies ss R s) (hl' : BranchFamilies ss R t)
    (hp : let _ := naturalTopology ss R m
          let _ := familyTopology (actualPlots ss R s)
          Topology.IsOpenEmbedding (put ss R m s))
    (hp' : let _ := naturalTopology ss R m
           let _ := familyTopology (actualPlots ss R t)
           Topology.IsOpenEmbedding (put ss R m t))
    (F : Total ss R ≃ DifferentialModuli.SmoothPart L (curveCoordinates A))
    (J : Actual ss R s ≃ Part L A (R s).N.domain)
    (J' : Actual ss R t ≃ Part L A (R t).N.domain)
    (hj : ∀ x, F (put ss R m s x) = (J x).val)
    (hj' : ∀ y, F (put ss R m t y) = (J' y).val)
    (C : GeometricChart (actualPlots ss R s)) (C' : GeometricChart (actualPlots ss R t))
    (a : C.D.Pts) (a' : C'.D.Pts) (he : (J (C.c a)).val = (J' (C'.c a')).val)
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts} {r : S}
    (k : ProductGerm J (flatProduct (R s).N L).product C a B b r)
    (k' : ProductGerm J' (flatProduct (R t).N L).product C' a' B' b' r)
    (hs : SmoothInCharts J (actualPlots ss R s)) :
    ∃ (φ : Coord C.D.dim → Coord C'.D.dim) (ψ : Coord C'.D.dim → Coord C.D.dim),
      PatchAgreement (fun x => (J x).val) (fun y => (J' y).val) C C' a a' φ ∧
      PatchAgreement (fun y => (J' y).val) (fun x => (J x).val) C' C a' a ψ ∧
      ∃ D : Coord C.D.dim ≃L[ℂ] Coord C'.D.dim,
        D.toContinuousLinearMap = fderiv ℂ φ a.val ∧
        D.symm.toContinuousLinearMap = fderiv ℂ ψ a'.val ∧
        ∃ E : ↥(verticalTangent B s b) ≃ₗ[ℂ] ↥(verticalTangent B' t b'),
          (∀ v, (k'.E (D v)).2.val = (E (k.E v).2).val) ∧
          (∀ v, (k'.E (D v)).1 = (k.E v).1) ∧
          (∀ v, k'.complexComponent (D v) = E (k.complexComponent v)) ∧
          ∃ (W : Coord B.D.dim → Coord B'.D.dim) (W' : Coord B'.D.dim → Coord B.D.dim),
            OverTransition (fiberChange (R s).N (R t).N L (k.overlapPoint k' he)) B B' b b' W ∧
            OverTransition (fiberChange (R s).N (R t).N L (k.overlapPoint k' he)).symm B' B b' b W' ∧
            (∀ v, (E v).val = fderiv ℂ W b.val v.val) ∧
            (∀ w, (E.symm w).val = fderiv ℂ W' b'.val w.val) := by
  obtain ⟨φ,hφ⟩ := comparison_transition ss R m s t hl hp hp' F J J' hj hj' C C' a a' he
  obtain ⟨ψ,hψ⟩ := comparison_transition ss R m t s hl' hp' hp F J' J hj' hj C' C a' a he.symm
  let p := fun x => (J x).val
  let q := fun y => (J' y).val
  have h : PatchAgreement p q C C' a a' φ := hφ
  have h' : PatchAgreement q p C' C a' a ψ := hψ
  have hi : Function.Injective p := Subtype.val_injective.comp J.injective
  have hi' : Function.Injective q := Subtype.val_injective.comp J'.injective
  refine ⟨φ,ψ,h,h',h.derivEquiv h' hi hi',rfl,rfl,?_⟩
  exact k.cross_equiv k' genus hs he hφ.1 hφ.2.1.self_of_nhds hφ.2.2

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
