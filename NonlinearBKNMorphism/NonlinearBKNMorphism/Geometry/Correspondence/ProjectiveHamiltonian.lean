import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixGauge
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianComparison

/-!
# Admissibility on compact projective fibers with Hamiltonian actions

The original Hamiltonian action gives all required generators. Neither a
choice of harmonic reduction nor a condition on the cohomology class of
the polarization enters the comparison of flat morphisms.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)


open NonlinearBKNMorphism.ProjectiveMonodromy
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow

/-- A Hamiltonian action for the given reference tensor. -/
def HasAction : Prop :=
  ∃ A : HamiltonianAction m.group m.algebra L.Y.carrier L.Y.model,
    ∀ y v w, A.form y v w = (m.form.eval (y,v,w)).im

variable {m} {I J : Type} [Fintype I] [Fintype J]

theorem HasAction.directions (ha : m.HasAction) :
    HamiltonianDirections L m.group m.form := by
  let _ := MatrixModel.complexLie.{u} L.G
  obtain ⟨A,hm⟩ := ha
  intro v hv
  have hs := (real_smooth (MatrixModel.coordinates.{u} L.G)).comp m.inclusion
  obtain ⟨a,hea⟩ := exists_moment (Z := m.algebra) L m.group hs v hv A
  exact ⟨fun y => A.μ y a,A.smooth.clm_apply contMDiff_const,
    fun y w => (hea y w).trans (congrArg Neg.neg (hm y _ w))⟩

theorem HasAction.regular [CompactSpace L.Y.carrier] (ha : m.HasAction)
    (a : Coordinates L.Y I) : RegularOrbits (L := L) a :=
  ha.directions.regular m.kahler m.compact a

theorem SmoothReduction.hasAction (r : m.SmoothReduction) : m.HasAction :=
  ⟨r.action,r.model⟩

variable {M : ReductiveOfKahlerType K} {n : MatrixMetric M}
    [CompactSpace L.Y.carrier] [CompactSpace M.Y.carrier]
    (h₁ : m.HasAction) (h₂ : n.HasAction)
    (a : Coordinates L.Y I) (b : Coordinates M.Y J)

def all_admissible : Admissible.Hom L M ≃ FlatMorphism L M :=
  admissibleEquiv a b (h₁.regular a) (h₂.regular b)

theorem all_admissible_val (f : Admissible.Hom L M) :
    all_admissible h₁ h₂ a b f = f.val := rfl

include h₁ h₂ a b in
theorem all_admissible_surjective :
    Function.Surjective (fun f : Admissible.Hom L M => f.val) :=
  (all_admissible h₁ h₂ a b).surjective

variable [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]

def all_flat_maps : Admissible.Hom L M ≃ FlatMaps L M :=
  geometricEquiv a b (h₁.regular a) (h₂.regular b)

theorem all_flat_maps_apply (f : Admissible.Hom L M) :
    all_flat_maps h₁ h₂ a b f = admissibleEmbedding L M f := rfl

include h₁ h₂ a b in
theorem admissible_onto : Function.Surjective (admissibleEmbedding L M) :=
  (all_flat_maps h₁ h₂ a b).surjective

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
