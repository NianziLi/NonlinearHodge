import ComplexFiberBundle.Topology.Surfaces.OrientedSurfaceHolonomyData
import ComplexFiberBundle.Topology.Surfaces.PrincipalSectionComparison
import ComplexFiberBundle.Topology.Surfaces.PointedPolygonSections
import ComplexFiberBundle.Topology.Surfaces.PuncturedPolygonSection
import ComplexFiberBundle.Topology.Surfaces.WordLift

noncomputable section
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections.PolygonEdgePresentation hiding Flat
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open NzLean.HolomorphicConnections.PolygonFace hiding vertex attach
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

def graph (P : Presentation s g) : C(Rose (Letter g),S) :=
  ⟨fun x => P.F (polygonRose g x),P.F.continuous.comp (polygonRose g).continuous⟩

theorem graph_vertex (P : Presentation s g) : graph P (vtx (Letter g)) = s := by
  exact (congrArg P.F (polygonRose_vertex g)).trans P.marked

def faceMap (P : Presentation s g) (e : Disk g ≃ₜ RoundDisk) : C(RoundDisk,S) :=
  ⟨fun x => P.F (projects e x),P.F.continuous.comp (projects e).continuous⟩

variable (d : Descent Z s) (P : Presentation s g) (τ : C(Rose (Letter g),Z.TotalSpace))

def readGraph : FrameRule d.p (Rose (Letter g)) G (PiOne s) where
  x₀ := d.x₀
  D := d.D
  ρ := d.ρ
  W := graph P
  read z y := difference Z (d.σ z) (τ y)
  equiv a z y _ := by
    have hh := difference_actRight Z (d.σ (deckEval d.D a z)) (τ y) (d.ρ a) 1
    rw [d.equivariant,right_one,mul_one] at hh
    exact (eq_inv_mul_iff_mul_eq.mp hh).symm

theorem generator_lifts (principal : PrincipalChanges Z)
    (hτ : ∀ y, Z.proj (τ y) = graph P y) (i : Letter g) :
    ∃ z : Path d.x₀ (deckEval d.D (loop (P.α i)) d.x₀),
      (∀ t, d.p (z t) = graph P (edge i t)) ∧
      Continuous (fun t => (readGraph d P τ).read (z t) (edge i t)) := by
  obtain ⟨z,hz⟩ := d.endpoint (P.α i)
  have eq (t : I) : d.p (z t) = graph P (edge i t) := (hz t).trans (P.edge_eq i t)
  refine ⟨z,eq,?_⟩
  let f : C(I,Z.TotalSpace) := ⟨fun t => d.σ (z t),d.cont.comp z.continuous⟩
  exact continuous_difference Z principal f (τ.comp (edge i).toContinuousMap)
    (fun t => (d.horizontal.1 (z t)).trans ((eq t).trans (hτ _).symm))

theorem lifted_boundary [PreconnectedSpace U]
    (principal : PrincipalChanges Z) (hq : IsCoveringMap q)
    (hτ : ∀ y, Z.proj (τ y) = graph P y) (ht : τ (vtx (Letter g)) = d.σ d.x₀)
    (w : Letter g → U) (hw : ∀ i, q (w i) = d.ρ (loop (P.α i))) :
    ∃ (z : Path d.x₀ d.x₀) (u : Path 1 (FreeGroup.lift w (relator g))),
      ∀ t : I, d.p (z t) = graph P (boundary g t) ∧
        q (u t) = difference Z (d.σ (z t)) (τ (boundary g t)) := by
  have hr := P.holonomy_relator (MonoidHom.id (PiOne s))
  have hroot : (readGraph d P τ).read d.x₀ (vtx (Letter g)) = 1 := by
    change difference Z _ (τ _) = _
    rw [ht,difference_self]
  have f := liftWord (R := readGraph d P τ) hq (fun i => loop (P.α i)) hr
    (d.hx₀.trans (graph_vertex P).symm) hroot (generator_lifts d P τ principal hτ) w hw
  obtain ⟨_,z,u,h⟩ := f
  exact ⟨z.cast rfl (shift_one d.D d.x₀).symm,u,h⟩

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
