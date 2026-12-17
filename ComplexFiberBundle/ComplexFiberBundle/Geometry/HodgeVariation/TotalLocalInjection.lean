import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicMarkedFamily

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  {P Q R : Patch.{u,v} V o} [ChartedSpace L P.X] [ChartedSpace L Q.X] [ChartedSpace L R.X]
  {x : P.D} {y : Q.D} {z : R.D} {f : Fiber P.p x ≃ₜ Fiber Q.p y} {g : Fiber Q.p y ≃ₜ Fiber R.p z}


omit [ChartedSpace L R.X] in
theorem total_locally_injective [CompactSpace S] [T2Space S] {gen : ℕ}
    (hg : HasGenus S gen) (h₂ : 2 ≤ gen) (H : TotalExtension V V L L o P.m Q.m f) :
    ∃ A ∈ 𝓝 x, InjOn H.E.base A := by
  let a := H.E.motion ⟨x,H.E.mem⟩
  let u := MarkedMaps.unitMark o
  let K := shift H u a
  have hm : MarkedMaps.Respects o (remark P.m u x) (remark Q.m a y) f := by
    refine ⟨u,rfl,fun s => ?_⟩
    change f (P.m x s) = Q.m y (a.e s)
    apply Subtype.ext
    have h : (f (P.m x s)).val = (Q.m (H.E.base x) (a.e s)).val :=
      (H.E.atCenter (P.m x s)).symm.trans (congrArg Subtype.val (H.E.change ⟨x,H.E.mem⟩ s))
    rwa [H.E.center] at h
  have hh := K.E.nearbyClass P.analytic Q.analytic hm
  obtain ⟨A,hA,hop,hx⟩ := _root_.eventually_nhds_iff.mp hh
  refine ⟨A,?_,?_⟩
  · exact hop.mem_nhds hx
  · intro b hb c hc hbc
    apply parameter_injective P hg h₂ u
    apply Subtype.ext
    have hb' := hA b hb
    have hc' := hA c hc
    change K.E.base b = K.E.base c at hbc
    rw [hbc] at hb'
    exact hb'.trans hc'.symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
