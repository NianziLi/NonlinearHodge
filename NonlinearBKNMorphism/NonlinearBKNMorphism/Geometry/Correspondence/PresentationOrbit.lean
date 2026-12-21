import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPluriharmonic
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticFiberStabilizer
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSuspensions

/-!
# Transferring an equivariant reduction between the two group atlases

The stabilizer is that of the given fiber tensor. Its analytic model
uses the imaginary part of that very tensor. Passage to left cosets
therefore requires neither a change of form nor a conjugation.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)


open PrincipalEquations GeometricData Axes
open NzLean.NonlinearHarmonicMetrics Definition515
variable (p : L.G.AnalyticPresentation)

local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => ComplexManifold.model (ReductiveGroup.AnalyticPresentation.G p)
local notation "H" => ComplexManifold.carrier (ReductiveGroup.AnalyticPresentation.G p)


/-- The metric stabilizer in the presentation of the first paper. -/
def presentedGroup : Subgroup H :=
  let _ := L.analyticAction p
  Corollary513.metricStabilizer (L.analyticHolomorphic p) m.kahler.realForm

theorem mem_presentedGroup (g : H) :
    g ∈ m.presentedGroup p ↔ p.e.symm g ∈ m.group := by
  change g ∈ m.presentedGroup p ↔ p.e.symm g ∈ (stabilizer L m.form : Set G)
  rw [sameStabilizer]
  exact L.analyticStabilizer p m.kahler g

theorem mem_forward (g : G) : p.e g ∈ m.presentedGroup p ↔ g ∈ m.group := by
  rw [m.mem_presentedGroup,p.e.symm_apply_apply]

def pullCoset : H ⧸ m.presentedGroup p → G ⧸ m.group := by
  refine Quotient.lift (fun g : H => QuotientGroup.mk (p.e.symm g)) ?_
  intro g h e
  apply QuotientGroup.eq.mpr
  rw [← map_inv,← map_mul,← m.mem_presentedGroup]
  exact QuotientGroup.eq.mp (Quotient.sound e)

theorem pullCoset_mk (g : H) :
    m.pullCoset p (QuotientGroup.mk g) = QuotientGroup.mk (p.e.symm g) := rfl

theorem pullCoset_smul (g : H) (u : H ⧸ m.presentedGroup p) :
    m.pullCoset p (g • u) = p.e.symm g • m.pullCoset p u := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
  change QuotientGroup.mk (p.e.symm (g * a)) = QuotientGroup.mk (p.e.symm g * p.e.symm a)
  rw [map_mul]

/-- Return to the original monodromy on the groupoid of the base. -/
theorem pullCoset_monodromy (γ : K.PiOne) (u : H ⧸ m.presentedGroup p) :
    m.pullCoset p (L.analyticMonodromy p (K.basedAut.symm γ) • u) =
      L.ρ γ • m.pullCoset p u := by
  rw [m.pullCoset_smul]
  change p.e.symm (p.e (L.ρ (K.basedAut (K.basedAut.symm γ)))) • _ = _
  rw [p.e.symm_apply_apply,K.basedAut.apply_symm_apply]

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
