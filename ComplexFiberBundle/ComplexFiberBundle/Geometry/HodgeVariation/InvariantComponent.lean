import ComplexFiberBundle.Geometry.HodgeVariation.CentralAutomorphismExtension
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDiskDeformation

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPatch SurfaceMarking.MarkedAtlas

universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {M : Cover D B κ} {E : M.Embeddings}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {o : SurfaceOrientation S} {m : S ≃ₜ X}

set_option maxHeartbeats 2400000

/-- A local action with orbit control on the level sets of the projection. -/
structure ActionGerm (E : M.Embeddings) where
  d : ↥(automorphisms X) → E.base → E.base
  p : ↥(automorphisms X) → E.base → X ≃ₜ X
  fix : ∀ k, d k E.origin = E.origin ∧ p k E.origin = k.val
  U : Set E.base
  openU : IsOpen U
  zero : E.origin ∈ U
  laws : ∀ b ∈ U, Laws d p b
  maps : ∀ k b, b ∈ U → d k b ∈ U ∧ ContinuousAt (d k) b ∧
    (∀ x, ContinuousAt (fun q : E.base × X => p k q.1 q.2) (b,x)) ∧
    HolomorphicMap (liftMap E E b (d k b) (p k b)) ∧
    HolomorphicMap (liftMap E E b (d k b) (p k b)).symm
  orbit : ∀ b ∈ U, ∀ c ∈ U, ∀ f : Fiber E.projection b ≃ₜ Fiber E.projection c,
    HolomorphicMap f → HolomorphicMap f.symm →
    ∃ k, d k b = c ∧ ∀ x, (f (E.includeFiber b x)).val.2 = p k b x

namespace ActionGerm
variable (H : ActionGerm E)

def component := pathComponentIn H.U E.origin

theorem origin_mem : E.origin ∈ H.component := mem_pathComponentIn_self H.zero

theorem invariant (k : ↥(automorphisms X)) : MapsTo (H.d k) H.component H.component := by
  have hc : ContinuousOn (H.d k) H.U := fun b hb => (H.maps k b hb).2.1.continuousWithinAt
  have hm : H.d k '' H.U ⊆ H.U := by
    rintro _ ⟨b,hb,rfl⟩
    exact (H.maps k b hb).1
  intro b hb
  have he := ((show JoinedIn H.U E.origin b from hb).map hc).mono hm
  rw [(H.fix k).1] at he
  exact he

def region := (Subtype.val : E.base → B) '' H.component

theorem region_open : IsOpen H.region := by
  let _ : LocallyPathConnectedSpace E.base := E.op.locallyPathConnectedSpace
  exact E.op.isOpenMap_subtype_val _ (H.openU.pathComponentIn E.origin)

theorem region_zero : 0 ∈ H.region := ⟨E.origin,H.origin_mem,rfl⟩

theorem region_sub : H.region ⊆ E.V := by
  rintro _ ⟨b,_,rfl⟩
  exact b.property

def model := E.shrink H.region H.region_open H.region_zero H.region_sub

theorem paths : PathConnectedSpace H.model.base :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((isPathConnected_pathComponentIn H.zero).image continuous_subtype_val)

def incl (b : H.model.base) : E.base := ⟨b.val,H.region_sub b.property⟩

theorem incl_component (b : H.model.base) : H.incl b ∈ H.component := by
  obtain ⟨c,hc,he⟩ := (show b.val ∈ H.region from b.property)
  exact (show c = H.incl b from Subtype.ext he) ▸ hc

theorem incl_mem (b : H.model.base) : H.incl b ∈ H.U :=
  pathComponentIn_subset (H.incl_component b)

theorem incl_continuous : Continuous H.incl :=
  continuous_subtype_val.subtype_mk _

theorem incl_inj : Function.Injective H.incl :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : E.base → B) h)

end ActionGerm

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
