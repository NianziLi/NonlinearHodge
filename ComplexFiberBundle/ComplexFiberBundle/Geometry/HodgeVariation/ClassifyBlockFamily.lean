import ComplexFiberBundle.Geometry.HodgeVariation.BlockTeichmuller
import ComplexFiberBundle.Geometry.HodgeVariation.BlockVerticalDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}


namespace BlockStructure

open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

def narrow (F : BlockStructure B S) (D : Opens (Coord n)) (hs : D ≤ B) :
    BlockStructure D S where
  J := F.J
  smooth x := (F.smooth x).mono fun _ h => ⟨hs h.1,h.2⟩
  square x p h := F.square x p ⟨hs h.1,h.2⟩
  base x p h := F.base x p ⟨hs h.1,h.2⟩
  change x y z hx hy b := F.change x y z hx hy ⟨b.val,hs b.property⟩

variable [CompactSpace S] [T2Space S] [IsManifold 𝓘(ℝ,SurfaceMarking.Plane) ∞ S]

/-- Read the marked universal family near an arbitrary parameter.
The vertical coordinate differentials intertwine the prescribed complex
structure, in every fixed real chart of the reference surface. -/
theorem classify (F : BlockStructure B S) (A : UnifiedDiskPatch.{u,u} o g) (t : B) (b : A.R.base)
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hJ : RealizesVertical (fun x => F.J x (t.val,chartAt SurfaceMarking.Plane x x))
      (A.R.marking A.m b)) :
    ∃ (φ : Coord n → A.R.base) (a : Coord n → DirectDiffeo o) (U : Set (Coord n)),
      φ t.val = b ∧ a t.val = MarkedMaps.unitMark o ∧ IsOpen U ∧ t.val ∈ U ∧
      U ⊆ (B : Set (Coord n)) ∧
      (∀ z ∈ U, ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ProductComparison.Parameter g) 1 φ z) ∧
      MarkedMotion o U a ∧ SpatialHol U (pulledCharts (A.R.familyCharts A.m) φ a) ∧
      JointChange U (pulledCharts (A.R.familyCharts A.m) φ a) ∧
      (let d := pulledCharts (A.R.familyCharts A.m) φ a
       ∀ i u, u ∈ U → ∀ s, s ∈ (d u i).source →
         ∀ x, s ∈ (chartAt SurfaceMarking.Plane x).source → ∀ v,
           let D := fderiv ℝ (d u i ∘ (chartAt SurfaceMarking.Plane x).symm)
             (chartAt SurfaceMarking.Plane x s)
           D (F.J x (u,chartAt SurfaceMarking.Plane x s) v) = Complex.I • D v) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (B.isOpen.mem_nhds t.property)
  let D : Opens (Coord n) := ⟨Metric.ball t.val r,Metric.isOpen_ball⟩
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball t.val r).isPreconnected
  let p : D := ⟨t.val,Metric.mem_ball_self hr⟩
  let E := F.narrow D hs
  let C : ∀ q, E.Patch q := fun q => Classical.choice (E.patch_exists q)
  obtain ⟨φ,a,U,hφ,ha,ho,ht,hU,hp,hm,hc,hg',hd⟩ :=
    E.to_teichmuller C A p b hg h2 hJ
  refine ⟨φ,a,U,hφ,ha,ho,ht,hU.trans hs,hp,hm,hc,hg',?_⟩
  exact E.coordinates_intertwine_on C (pulledCharts (A.R.familyCharts A.m) φ a) hU hd

end BlockStructure

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
