import ComplexFiberBundle.Topology.Surfaces.HolonomyRead
import ComplexFiberBundle.Topology.Surfaces.PolygonSectionTransition

noncomputable section
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonEdgePresentation hiding Flat
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open NzLean.HolomorphicConnections.PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
namespace ComplexFiberBundle.Topology.Surfaces.Clutching
set_option maxHeartbeats 2400000

def turn (t : I) : Circle := Circle.exp (t.val * (2 * Real.pi))

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]
@[simp] theorem turn_one : turn 1 = 1 := by simp [turn]

theorem turn_continuous : Continuous turn :=
  Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)

def delayed (g : ℕ) := (boundary g).trans (Path.refl _)

theorem delayed_point (g : ℕ) (t : I) :
    PolygonEdgePresentation.attach (boundary g) (PolygonEdgePresentation.edge () t) =
    delayed g t := by
  let p := boundary g
  have left (i : I) : attach p (halfEdge () false i) = p i := by
    change attach p (Tube.band (endA Unit) (endB Unit) (⟨((),false)⟩,i)) = p i
    by_cases h₀ : i = 0
    · subst i
      rw [Tube.bandZero,p.source]
      rfl
    by_cases h₁ : i = 1
    · subst i
      rw [Tube.bandOne,p.target]
      rfl
    rw [Tube.bandMid _ _ _ _ h₀ h₁]
    rfl
  have right (i : I) : attach p (halfEdge () true i) = vtx (Letter g) := by
    change attach p (Tube.band (endA Unit) (endB Unit) (⟨((),true)⟩,i)) = vtx (Letter g)
    by_cases h₀ : i = 0
    · subst i
      rw [Tube.bandZero]
      rfl
    by_cases h₁ : i = 1
    · subst i
      rw [Tube.bandOne]
      rfl
    rw [Tube.bandMid _ _ _ _ h₀ h₁]
    rfl
  simp only [PolygonEdgePresentation.edge, delayed,Path.trans_apply]
  split
  · exact left _
  · exact right _

variable {S G ι U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : FiberBundleCore ι S G} {s : S} {g : ℕ}
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  {q : U →* G}
  (P : Presentation s g) (e : Disk g ≃ₜ RoundDisk)

lemma read_clock (he : RegularReading g e) :
    ∃ a : I → I, Continuous a ∧ Monotone a ∧ a 0 = 0 ∧ a 1 = 1 ∧
    ∀ t, P.diskMap e (diskRim (turn (a t))) = P.roseMap (delayed g t) := by
  obtain ⟨a,hc,hm,h₀,h₁,h⟩ :=
    reading_parameter (projects e) (tracks_reading _ he) (reading_zero _ he)
  refine ⟨a,hc,hm,h₀,h₁,fun t => ?_⟩
  rw [← delayed_point g t]
  exact congrArg P.F (h t).symm

lemma corner_projection (he : RegularReading g e) : P.diskMap e (diskRim 1) = s := by
  obtain ⟨a,_,_,h₀,_,h⟩ := read_clock P e he
  have h' := h 0
  rw [h₀,turn_zero,Path.source] at h'
  exact h'.trans (graph_vertex P)

omit [IsTopologicalGroup U] [IsTopologicalGroup G] in
theorem wait_at_vertex (d : Descent Z s) (τ : C(Rose (Letter g),Z.TotalSpace))
    {b : U} (z : Path d.x₀ d.x₀) (u : Path 1 b)
    (h : ∀ t : I, d.p (z t) = graph P (boundary g t) ∧
      q (u t) = difference Z (d.σ (z t)) (τ (boundary g t))) :
    ∃ (z' : Path d.x₀ d.x₀) (u' : Path 1 b),
    ∀ t : I, d.p (z' t) = graph P (delayed g t) ∧
      q (u' t) = difference Z (d.σ (z' t)) (τ (delayed g t)) := by
  refine ⟨z.trans (Path.refl _),u.trans (Path.refl _),fun t => ?_⟩
  simp only [delayed,Path.trans_apply]
  split
  · exact h _
  · have h' := h 1
    rw [z.target,Path.target,u.target] at h'
    exact h'

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
