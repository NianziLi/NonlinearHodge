import ComplexFiberBundle.Topology.Surfaces.DiskGauge
import ComplexFiberBundle.Topology.Surfaces.PolygonSectionTransition
import ComplexFiberBundle.Geometry.WeilCriterion.LiftedRelatorTorsion
open ComplexFiberBundle.Algebra.LieGroups
open NonlinearHodge.PaperGeometry

noncomputable section
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open NonlinearHodge.PaperGeometry.FlatCharts
namespace ComplexFiberBundle.Topology.Surfaces.Clutching
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : FiberBundleCore ι S G} {s : S} {g : ℕ}
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  {q : U →* G}
  (d : Descent Z s) (P : Presentation s g) (e : Disk g ≃ₜ RoundDisk)

/-- A based clutching description. The disk section and the section
on the complement of the centre differ on each punctured radius by
the same element of the structure group. The positive loop is read on
the unit circle. This condition makes no use of a flat connection,
holonomy, or a covering group. -/
def Representative (Z : FiberBundleCore ι S G) (v : Z.TotalSpace)
    (P : Presentation s g) (f : C(Circle,G)) : Prop :=
  ∃ (e : Disk g ≃ₜ RoundDisk) (he : RegularReading g e) (M : Matching Z v P e f)
    (u : C({x : S // x ≠ P.diskMap e diskOrigin},Z.TotalSpace)),
    (∀ x, Z.proj (u x) = x.val) ∧
    ∀ z : RoundDisk, ∀ hz : z.val ≠ 0,
      u ⟨P.diskMap e z,diskNoncenter (P.diskMap_fibre e he) z hz⟩ =
        actRight Z (M.δ z) (f (unitAngle z hz))

/-- The obstruction to extending the section over the oriented face,
in the fundamental group of G based at the identity. -/
def Characteristic (Z : FiberBundleCore ι S G) (v : Z.TotalSpace)
    (P : Presentation s g) (c : FundamentalGroup G 1) : Prop :=
  ∃ f, Representative Z v P f ∧ ∃ l : Path (1 : G) 1, (∀ t, l t = f (turn t)) ∧
    FundamentalGroup.fromPath (X := TopCat.of G) (x := 1)
      (Path.Homotopic.Quotient.mk l) = c

theorem characteristic_exists [PathConnectedSpace G]
    (flat : Flat Z) (principal : PrincipalChanges Z)
    (v : Z.TotalSpace) (hv : Z.proj v = s) :
    ∃ c, Characteristic Z v P c := by
  obtain ⟨e,he⟩ := regular_reading g
  obtain ⟨τ,hτ,hb⟩ := roseSection Z flat principal (graph P) (graph_vertex P) ⟨v,hv⟩
  obtain ⟨δ,hδ,hc⟩ := flatDiskSection Z flat (P.diskMap e) (diskRim 1) v
    (hv.trans (corner_projection P e he).symm)
  obtain ⟨f,hf,u,hu,h⟩ := P.polygonSectionTransition e he Z principal τ hτ δ hδ
  have h₁ : f 1 = 1 := by
    apply right_injective Z (δ (diskRim 1))
    rw [hf 1 (vtx (Letter g)) ((corner_projection P e he).trans (graph_vertex P).symm),
      hb,right_one,hc]
  let l : Path (1 : G) 1 :=
    ⟨⟨fun t => f (turn t),f.continuous.comp turn_continuous⟩,by simpa using h₁,by simpa using h₁⟩
  exact ⟨_,f,⟨e,he,⟨τ,δ,hτ,hb,hδ,hc,hf⟩,u,hu,h⟩,l,fun _ => rfl,rfl⟩

variable [ConnectedSpace G] [SimplyConnectedSpace U]

theorem characteristic_endpoint (principal : PrincipalChanges Z)
    (hq : IsCoveringMap q) (c : FundamentalGroup G 1)
    (hc : Characteristic Z (d.σ d.x₀) P c)
    (w : Letter g → U) (hw : ∀ i, q (w i) = d.ρ (loop (P.α i))) :
    (endpointKernelEquiv q hq c).val = FreeGroup.lift w (relator g) := by
  obtain ⟨f,⟨e,he,M,_⟩,l,hl,rfl⟩ := hc
  obtain ⟨r,hr⟩ := transition_endpoint d P e he principal hq M w hw
  rw [endpointKernelEquiv_fromPath]
  have h0 : l.toContinuousMap 0 = q 1 := l.source.trans q.map_one.symm
  let a := hq.liftPath l.toContinuousMap 1 h0
  have ha : ⇑a = ⇑r := by
    apply hq.eq_of_comp_eq a.continuous r.continuous ?_ 0
    · exact (hq.liftPath_zero _ _ h0).trans r.source.symm
    · exact (hq.liftPath_lifts _ _ h0).trans (funext fun t => (hl t).trans (hr t).symm)
  exact (congrFun ha 1).trans r.target

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
