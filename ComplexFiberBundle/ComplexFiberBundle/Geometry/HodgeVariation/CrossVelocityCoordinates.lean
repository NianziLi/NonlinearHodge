import ComplexFiberBundle.Geometry.HodgeVariation.ProductFiberDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.ProductVelocityChange

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {s t r r' : S}
    {N : MarkedNeighborhood A s} {M : MarkedNeighborhood A t}
    {D D' : Type*} {plots : Plots D} {plots' : Plots D'} {U U' : Set S}
    {H : D ≃ Part L A U} {H' : D' ≃ Part L A U'}
    {C : GeometricChart plots} {C' : GeometricChart plots'} {a : C.D.Pts} {a' : C'.D.Pts}
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts}
    (k : ProductGerm H (flatProduct N L).product C a B b r)
    (k' : ProductGerm H' (flatProduct M L).product C' a' B' b' r')

def overlapPoint (k : ProductGerm H (flatProduct N L).product C a B b r)
    (k' : ProductGerm H' (flatProduct M L).product C' a' B' b' r')
    (hc : (H (C.c a)).val = (H' (C'.c a')).val) : ↥(N.domain ∩ M.domain) :=
  ⟨(H (C.c a)).val.val.1,k.mem,by rw [hc]; exact k'.mem⟩

include k in
theorem chart_base : (B.c b).1 = s := by
  change (chartPoint B b).val.1 = s
  rw [← k.center]
  exact ((flatProduct N L).τ ⟨(H (C.c a)).val,k.mem⟩).2.property

theorem coordinate_value (x : SmoothPart L (curveCoordinates A))
    (hn : x.val.1 ∈ N.domain) :
    fiberCoordinate N L ⟨x.val.1,hn⟩ ⟨x,rfl⟩ = ((flatProduct N L).τ ⟨x,hn⟩).2 := rfl

theorem change_apply_coord (a : ↥(N.domain ∩ M.domain))
    (x : FiberSpace L (curveCoordinates A) a.val) :
    fiberChange N M L a (fiberCoordinate N L ⟨a.val,a.property.1⟩ x) =
      fiberCoordinate M L ⟨a.val,a.property.2⟩ x := by
  unfold fiberChange
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]

theorem fiber_change_at (x y : SmoothPart L (curveCoordinates A))
    (hn : x.val.1 ∈ N.domain) (hm : y.val.1 ∈ M.domain) (he : x = y) :
    fiberChange N M L ⟨x.val.1,hn,by rw [he]; exact hm⟩
        ((flatProduct N L).τ ⟨x,hn⟩).2 =
      ((flatProduct M L).τ ⟨y,hm⟩).2 := by
  subst y
  rw [← coordinate_value (N := N) x hn,← coordinate_value (N := M) x hm]
  exact change_apply_coord (N := N) (M := M) ⟨x.val.1,hn,hm⟩ ⟨x,rfl⟩

theorem fiber_center (hc : (H (C.c a)).val = (H' (C'.c a')).val) :
    (fiberChange N M L (k.overlapPoint k' hc) ⟨chartPoint B b,k.chart_base⟩).val =
      chartPoint B' b' := by
  have he : (⟨chartPoint B b,k.chart_base⟩ : FiberSpace L (curveCoordinates A) s) =
      ((flatProduct N L).τ ⟨(H (C.c a)).val,k.mem⟩).2 := Subtype.ext k.center.symm
  rw [he]
  exact (congrArg Subtype.val (fiber_change_at (N := N) (M := M) _ _ k.mem k'.mem hc)).trans
    k'.center

theorem fiber_change_near
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hs : SmoothInCharts H plots) (hc : (H (C.c a)).val = (H' (C'.c a')).val) :
    ∀ᶠ z in 𝓝 a.val, ∀ (u : C.D.Pts) (u' : C'.D.Pts),
      u.val = z → (H (C.c u)).val = (H' (C'.c u')).val →
      ∀ (hn : (H (C.c u)).val.val.1 ∈ N.domain) (hm : (H' (C'.c u')).val.val.1 ∈ M.domain),
      fiberChange N M L (k.overlapPoint k' hc) ((flatProduct N L).τ ⟨(H (C.c u)).val,hn⟩).2 =
        ((flatProduct M L).τ ⟨(H' (C'.c u')).val,hm⟩).2 := by
  have ho := (N.isOpen.inter M.isOpen).isOpenEmbedding_subtypeVal.isOpenMap
  have hd := ho.image_mem_nhds (fiberChange_locally_constant N M L genus (k.overlapPoint k' hc))
  have hh := (source_base_cont hs C a).eventually hd
  have hv := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hh
  filter_upwards [hv] with z hz
  intro u u' hu he hn hm
  obtain ⟨p,⟨j,hj,h⟩,ep⟩ := hz
  have hp : p = u := Subtype.ext (ep.trans hu.symm)
  subst p
  let i : ↥(N.domain ∩ M.domain) := ⟨(H (C.c u)).val.val.1,hn,by rw [he];exact hm⟩
  have hi : j = i := Subtype.ext h
  subst j
  rw [← hj]
  exact fiber_change_at _ _ hn hm he

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
