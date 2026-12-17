import ComplexFiberBundle.Geometry.HodgeVariation.MarkedClassificationOnSets
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonNaturality

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison


open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedGluing
namespace Universal


universe u v
variable {W : Type v} [TopologicalSpace W] [ChartedSpace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.Plane W]
    {B U : Type*} {V : Type u} [TopologicalSpace V] {p : V → U}
    [∀ t, ChartedSpace ℂ (MarkedGluing.Fiber p t)]
    (o : SurfaceOrientation W)
    (hx : ∀ t, ComplexAtlas (MarkedGluing.Fiber p t)) (m : ∀ t, W ≃ₜ MarkedGluing.Fiber p t)
    (Y : B → Curve.{u,v} W) (φ : U → B)
    {ψ : U → Classes.{u,v} o}
    {F : V ≃ MarkedGluing.Pullback (forget o) ψ}

/-- The set component of the marked family isomorphism determines the
fiber comparison to any choice of the representing marked curves.
We also recover the prescribed point in the universal pointed curve. -/
theorem represented_fiber (h : Matches o hx m ψ F)
    (hY : ∀ t, classOf o (Y (φ t)) = ψ t) (t : U) :
    ∃ I : Iso o (Y (φ t)) (MarkedPoints.curve hx m t), ∀ x : (Y (φ t)).X,
      (F (I.e x).val).val.2 = pointOf o (Y (φ t)) x := by
  obtain ⟨A,hA,f,hf⟩ := h.2 t
  obtain ⟨a⟩ := class_eq.mp ((hY t).trans hA.symm)
  refine ⟨a.trans f.symm,fun x => ?_⟩
  refine (hf ((a.trans f.symm).e x)).trans ?_
  exact point_eq.mpr ⟨a.symm,by
    change a.e.symm (f.e (f.e.symm (a.e x))) = x
    rw [f.e.apply_symm_apply,a.e.symm_apply_apply]⟩

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {f : X → S} {A : SmoothProjectiveCurves f} {s : S}
    (N : MarkedNeighborhood A s)
    [ChartedSpace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.Plane (CurveFiber f s)]

/-- The marking written on the restricted total curve by `MarkedDolbeaultPullback`. -/
def onRestriction {V : Type*} [TopologicalSpace V] {p : V → ↥N.domain}
    (j : ∀ t, MarkedGluing.Fiber p t ≃ₜ CurveFiber f t.val) (t : ↥N.domain) :
    CurveFiber f s ≃ₜ MarkedGluing.Fiber p t :=
  (N.marking.fiber t).trans (j t).symm

section
variable {V : Type u} [TopologicalSpace V] {p : V → ↥N.domain}
    [∀ t, ChartedSpace ℂ (MarkedGluing.Fiber p t)]
    (j : ∀ t, MarkedGluing.Fiber p t ≃ₜ CurveFiber f t.val)
    (o : SurfaceOrientation (CurveFiber f s))
    (hx : ∀ t, ComplexAtlas (MarkedGluing.Fiber p t))
    (Y : B → Curve.{u,_} (CurveFiber f s)) (φ : ↥N.domain → B)
    (I : ∀ t, Iso o (Y (φ t)) (MarkedPoints.curve hx (onRestriction N j) t))

def surfaceMap (t : ↥N.domain) : CurveFiber f s ≃ₜ CurveFiber f t.val :=
  ((Y (φ t)).mark.trans (I t).e).trans (j t)

/-- The radial trivialization is the identity at the center.
Apply the isotopy condition in the marked isomorphism. -/
theorem marking_homotopy
    (hfix : ∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x) (t : ↥N.domain) :
    (⟨N.marking.between ⟨s,N.mem⟩ t,(N.marking.between ⟨s,N.mem⟩ t).continuous⟩ :
        C(CurveFiber f s,CurveFiber f t.val)).Homotopic
      ⟨surfaceMap N j o hx Y φ I t,(surfaceMap N j o hx Y φ I t).continuous⟩ := by
  let J : C(MarkedGluing.Fiber p t,CurveFiber f t.val) := ⟨j t,(j t).continuous⟩
  have H := (ContinuousMap.Homotopic.refl J).comp (I t).marked.homotopic
  have eq : (⟨N.marking.between ⟨s,N.mem⟩ t,(N.marking.between ⟨s,N.mem⟩ t).continuous⟩ :
      C(CurveFiber f s,CurveFiber f t.val)) =
      J.comp (⟨onRestriction N j t,(onRestriction N j t).continuous⟩ :
        C(CurveFiber f s,MarkedGluing.Fiber p t)) := by
    ext x
    have hs : (N.marking.fiber ⟨s,N.mem⟩).symm x = x :=
      (N.marking.fiber ⟨s,N.mem⟩).injective (by rw [Homeomorph.apply_symm_apply,hfix])
    change (N.marking.fiber t ((N.marking.fiber ⟨s,N.mem⟩).symm x)).val =
      (j t ((j t).symm (N.marking.fiber t x))).val
    rw [hs,(j t).apply_symm_apply]
  rw [eq]
  exact H.symm

end

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
