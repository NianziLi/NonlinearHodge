import ComplexFiberBundle.Geometry.HodgeVariation.IsomonodromyDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamTransition

noncomputable section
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

/-- The actual flat class on the surface fixed by the marking. -/
def markedClass (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ N.domain) :=
  pullClass (LieCharts.ofComplex e L)
    (N.marking.between ⟨s,N.mem⟩ ⟨x.val.1,hx⟩) (transportClass x.val.2)

theorem markedClass_eq (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ N.domain) :
    markedClass N x hx = flatValue ((flatProduct N L).τ ⟨x,hx⟩).2 :=
  (flatProduct_value N ⟨x.val.1,hx⟩ (⟨x,rfl⟩ : FiberSpace L (curveCoordinates A) x.val.1)).symm

theorem markedClass_overlap (L : ComplexLieChart e)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (a : ↥(N.domain ∩ M.domain)) :
    ∀ᶠ y in 𝓝 a.val, ∃ hy : y ∈ N.domain ∩ M.domain,
      ∀ (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 = y),
        markedClass M x (hx.symm ▸ hy.2) =
          pullClass (LieCharts.ofComplex e L) (surfaceChange N M a)
            (markedClass N x (hx.symm ▸ hy.1)) := by
  have ho := (N.isOpen.inter M.isOpen).isOpenEmbedding_subtypeVal.isOpenMap
  have ht := ho.image_mem_nhds (overlap_change N M L genus a)
  filter_upwards [ht] with y hy
  obtain ⟨u,hu,rfl⟩ := hy
  refine ⟨u.property,?_⟩
  intro x hx
  rw [markedClass_eq,markedClass_eq]
  let z : FiberSpace L (curveCoordinates A) u.val := ⟨x,hx⟩
  exact (congrArg flatValue (hu z)).trans (fiberChange_class N M L a _)

theorem source_base_cont (hs : SmoothInCharts H plots) (C : GeometricChart plots) (a : C.D.Pts) :
    ContinuousAt (fun t => (H (C.c t)).val.val.1) a := by
  let := familyTopology plots
  obtain ⟨B,b,hb⟩ := (H (C.c a)).val.property
  have he : chartPoint B b = (H (C.c a)).val := Subtype.ext hb
  obtain ⟨F,_,hc,_,hf,_,_,hp,_⟩ := hs C a B b he
  have ht : ContinuousAt (fun z => (H z).val) (C.c a) :=
    chart_cont B.openD (chart_embedding C) (chartPoint_open B).continuous
      he.symm hc hf.continuousAt hp
  exact (projection_continuous L (curveCoordinates A)).continuousAt.comp
    (ht.comp (chart_embedding C).continuous.continuousAt)

namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)

/-- The section has exactly the prescribed marked flat class in
every marking around the same point, on a whole neighborhood. -/
theorem retracts_fixed {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R)
    (hs : SmoothInCharts H plots)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hM : (H (C.c a)).val.val.1 ∈ M.domain) :
    ∀ᶠ z in 𝓝 a.val, ∃ (u v : C.D.Pts)
      (hv : (H (C.c v)).val.val.1 ∈ M.domain),
      u.val = z ∧ v.val = R z ∧
      (H (C.c v)).val.val.1 = (H (C.c u)).val.val.1 ∧
      markedClass M (H (C.c v)).val hv = markedClass M (H (C.c a)).val hM := by
  let d : ↥(N.domain ∩ M.domain) := ⟨(H (C.c a)).val.val.1,k.mem,hM⟩
  have hd := markedClass_overlap N M L genus d
  have hh := (source_base_cont hs C a).eventually hd
  have ho := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hh
  obtain ⟨_,hd₀⟩ := hd.self_of_nhds
  filter_upwards [h.2.2,ho] with z hz h₁
  obtain ⟨u,v,hu,hv,eu,ev,he⟩ := hz
  obtain ⟨u',h',e'⟩ := h₁
  have huu : u' = u := Subtype.ext (e'.trans eu.symm)
  subst u'
  obtain ⟨h₀,hc⟩ := h'
  have hb : (H (C.c v)).val.val.1 = (H (C.c u)).val.val.1 := by
    let T := (flatProduct N L).product
    exact (T.base_eq ⟨(H (C.c v)).val,hv⟩).symm.trans
      ((congrArg (fun p => p.1.val) he).trans (T.base_eq ⟨(H (C.c u)).val,hu⟩))
  refine ⟨u,v,hb.symm ▸ h₀.2,eu,ev,hb,?_⟩
  rw [hc _ hb,hd₀ (H (C.c a)).val rfl,markedClass_eq,markedClass_eq]
  have hsnd := congrArg Prod.snd he
  exact congrArg (pullClass (LieCharts.ofComplex e L) (surfaceChange N M d))
    (congrArg flatValue hsnd)

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
