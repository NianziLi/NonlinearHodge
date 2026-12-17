import ComplexFiberBundle.Geometry.HodgeVariation.SmoothRelativeComparison
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonCrossEquiv
import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicKSChange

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

variable (J : Actual ss R s ≃ Part L A (R s).N.domain)
    (J' : Actual ss R t ≃ Part L A (R t).N.domain)

def TwistAgreement : Prop :=
  ∀ (C : GeometricChart (actualPlots ss R s)) (C' : GeometricChart (actualPlots ss R t))
    (a : C.D.Pts) (a' : C'.D.Pts) (he : (J (C.c a)).val = (J' (C'.c a')).val)
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts} {r : S}
    (k : ProductGerm J (flatProduct (R s).N L).product C a B b r)
    (k' : ProductGerm J' (flatProduct (R t).N L).product C' a' B' b' r),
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
            (∀ w, (E.symm w).val = fderiv ℂ W' b'.val w.val) ∧
            (∀ μ, D (k.ksField μ) = k'.ksField μ) ∧
            (∀ v, D (k.ksTensor v) = k'.ksTensor (D v)) ∧
            (∀ v, k'.betaBack (D v) = fderiv ℂ W b.val (k.betaBack v)) ∧
            (∀ v, k'.betaForth (E v) = D (k.betaForth v))

theorem twist_agreement (hl : BranchFamilies ss R s) (hl' : BranchFamilies ss R t)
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
    (hs : SmoothInCharts J (actualPlots ss R s)) :
    TwistAgreement ss R s t J J' := by
  intro C C' a a' he B B' b b' r k k'
  obtain ⟨φ,ψ,hφ,hψ,D,hd,he',E,h₂,h₁,hc,W,W',hw,hw',hE,hE'⟩ :=
    comparison_cross_equiv ss R m s t hl hl' hp hp' F J J' hj hj' C C' a a' he k k' hs
  have hk := k.ks_velocity_change k' D.toContinuousLinearMap E h₂ h₁
  refine ⟨φ,ψ,hφ,hψ,D,hd,he',E,h₂,h₁,hc,W,W',hw,hw',hE,hE',hk.1,hk.2,?_,?_⟩
  · intro v
    have eq := (congrArg Subtype.val (hc v)).trans (hE (k.complexComponent v))
    unfold complexComponent at eq
    rw [one_div] at eq
    exact eq
  · have hlift (v : ↥(verticalTangent B s b)) :
        k'.E.symm (0,E v) = D (k.E.symm (0,v)) := by
      apply k'.E.injective
      rw [k'.E.apply_symm_apply]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [h₁,k.E.apply_symm_apply]
      · rw [h₂,k.E.apply_symm_apply]
    intro v
    simp only [betaForth,linearPart]
    rw [← map_smul E Complex.I v,hlift,hlift,
      ← Complex.coe_smul,← Complex.coe_smul (Real.sqrt 2)⁻¹,
      map_smul D,map_sub,map_smul D]

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
