import NonlinearBKNMorphism.Geometry.Correspondence.ComponentAction
import NonlinearBKNMorphism.Geometry.Correspondence.ComponentEmbedding
import NonlinearBKNMorphism.Geometry.Correspondence.FrameExistence
import NonlinearBKNMorphism.Geometry.Correspondence.FrameRestriction
import NonlinearBKNMorphism.Geometry.Correspondence.LinearCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.SpanRestriction

/-!
# Regularity from projective linearity, component by component

For each orbit, restrict the matrices to the span of the connected
component of the starting point. The projective frame there recovers
a holomorphic projective representation. Its regularity yields local
polynomial representatives back in the original coordinates.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open LinearSlice AffineCoordinates Equivariance JointAuxiliary
open scoped Manifold ContDiff Topology
open Set

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J] {K : KahlerBase.{u}}
    {L M : ReductiveOfKahlerType K} {c : Coordinates L.Y I} {d : Coordinates M.Y J}

namespace LinearOrbits

variable (h : LinearOrbits L c)

theorem preserves (g : L.G.Points) (y : L.Y.carrier)
    (x : (component L.Y y).carrier) :
    ∃ z, ∃ a : ℂ, h.matrix g ((c.component y).lift x).ofLp =
      a • ((c.component y).lift z).ofLp := by
  have hx : inclusion L.Y y x ∈ connectedComponent y := by
    rw [← range_inclusion]
    exact mem_range_self x
  have ht := L.act_mem_connectedComponent g (inclusion L.Y y x)
  rw [← connectedComponent_eq hx,← range_inclusion] at ht
  obtain ⟨z,hz⟩ := ht
  obtain ⟨a,_,ha⟩ := h.represents g (inclusion L.Y y x)
  exact ⟨z,a,by rw [Coordinates.component_lift,Coordinates.component_lift,hz,ha]⟩

theorem component_representation (y : L.Y.carrier) :
    let q := c.component y
    ∃ r : PlotRepresentation L (Fin (Module.finrank ℂ q.liftSpan)),
      ∀ g v, Coordinates.inclusion q.liftSpan (r.matrix g v) =
        h.matrix g (Coordinates.inclusion q.liftSpan v) := by
  let q := c.component y
  let R := fun g => q.restrictMatrix (h.matrix g) (h.preserves g y)
  let e := Coordinates.inclusion q.liftSpan
  have hr (g v) : e (R g v) = h.matrix g (e v) :=
    q.inclusion_restrictMatrix (h.matrix g) (h.preserves g y) v
  obtain ⟨b,hb⟩ := q.full.exists_frame q.liftSpan_full
  have hi := Coordinates.inclusion_injective q.liftSpan
  have hf (v) (hv : v ∈ insert (∑ i, b i) (range b)) :
      ∃ z : L.Y.carrier, ∃ a : ℂ, a ≠ 0 ∧ e v = a • (c.lift z).ofLp := by
    obtain ⟨x,a,ha,ea⟩ := hb v hv
    refine ⟨inclusion L.Y y x,a,ha,?_⟩
    dsimp only [e]
    rw [ea,map_smul,q.inclusion_full]
    rfl
  obtain ⟨r,er⟩ := h.representation e hi R hr b hf
  exact ⟨r,by rw [er]; exact hr⟩

include h in
/-- Regularity uses no joint choices of matrices, no auxiliary
faithfulness condition, and no connectedness assumption on the fiber. -/
theorem regular : RegularOrbits (L := L) c := by
  intro y
  let q := c.component y
  let v := (q.full.lift (center L.Y y)).ofLp
  have hv : v ≠ 0 := by
    intro hv
    exact q.full.nonzero _ (by ext i; exact congrFun hv i)
  have he : Coordinates.inclusion q.liftSpan v = (c.lift y).ofLp :=
    q.inclusion_full (center L.Y y)
  obtain ⟨r,hr⟩ := h.component_representation y
  apply linear_coordinates (r.regular v hv) (Coordinates.inclusion q.liftSpan)
  intro g
  rw [hr,he]
  exact h.represents g y

end LinearOrbits

open Graphs.Suspension
attribute [local instance] projRealModel projRealTower underlying

variable [CompactSpace L.Y.carrier] [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]

/-- The inclusion of admissible maps is an equivalence when both
actions preserve projective embeddings by projective transformations. -/
def linearEquiv (a : LinearOrbits L c) (b : LinearOrbits M d) :
    Admissible.Hom L M ≃ PathCover.FlatMaps L M :=
  geometricEquiv c d a.regular b.regular

theorem linear_onTotal (a : LinearOrbits L c) (b : LinearOrbits M d)
    (f : Admissible.Hom L M) (x : L.Total) :
    (linearEquiv a b f).val.map ((PathCover.atlas K).identity L x) =
      (PathCover.atlas K).identity M (f.val.onTotal x) := rfl

end NonlinearBKNMorphism.ProjectiveMonodromy
