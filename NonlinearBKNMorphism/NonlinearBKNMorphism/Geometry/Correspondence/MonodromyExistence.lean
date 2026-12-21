import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicSheets
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveHamiltonian
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSimpsonFamily

/-!
# The Donaldson–Corlette reduction for the original monodromy

We keep the Kähler tensor supplied with the matrix model. The analytic
correspondence uses the original reductivity hypothesis on the based
representation, including when its image has nontrivial component group.
All conclusions use the same equivariant map to the symmetric space.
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

open NzLean.NonlinearHarmonicMetrics Definition515
variable (p : L.G.AnalyticPresentation)

local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => ComplexManifold.model (ReductiveGroup.AnalyticPresentation.G p)
local notation "H" => ComplexManifold.carrier (ReductiveGroup.AnalyticPresentation.G p)

open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil)

set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 6

local notation "K₀" => presentedGroup m p

theorem presented_compact : CompactRealFormVelocity p.G K₀ := by
  let _ := L.analyticAction p
  have hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action m.form) := by
    rw [← sameStabilizer L m.form]
    exact m.compact
  exact (L.analyticRealForm p m.kahler hr).velocity

/-- Existence in each analytic presentation with the chosen base form.
This assertion does not require a Hamiltonian action. -/
theorem equivariant_harmonic_map
    (ωS : {w : S → Bil B // IsKahler w}) :
    let _ := K.pathAction
    ∃ f : K.Paths → H ⧸ K₀,
      (∀ (γ : K.Loops) (q : K.Paths), f (γ • q) = L.analyticMonodromy p γ • f q) ∧
      harmonicOnQuotient K.S p.G Total.point ωS.val K₀ f ∧
      m.SheetEquations p f := by
  let _ := K.pathAction
  let _ := L.analyticAction p
  let η : {w : Y → Bil V // IsKahler w} :=
    ⟨m.kahler.realForm,m.kahler.realForm_isKahler⟩
  have hk := m.presented_compact p
  have h := L.analyticSimpsonCorrespondence p ωS η hk
  obtain ⟨f,he,hf⟩ := (L.analyticSimpsonData_iff p ωS η hk).mp h
  exact ⟨f,he,hf,m.harmonic_sheets p (L.analyticReductive p) hk ωS.property hf he⟩

variable [Nonempty L.Y.carrier]

/-- For any Hamiltonian reference metric the reduction needed to
construct the suspension exists. Its value is the pullback of the
Donaldson–Corlette map for the very same Kähler forms. -/
theorem realization_of_monodromy
    (ωS : {w : S → Bil B // IsKahler w}) (ha : m.HasAction) :
    let _ := K.pathAction
    ∃ (f : K.Paths → H ⧸ K₀) (r : m.SmoothReduction),
      (∀ (γ : K.Loops) (q : K.Paths), f (γ • q) = L.analyticMonodromy p γ • f q) ∧
      harmonicOnQuotient K.S p.G Total.point ωS.val K₀ f ∧ r.Harmonic ∧
      ∀ q : PathCover K, r.orbit q = m.pullCoset p (f (K.toPaths q)) := by
  let _ := K.pathAction
  obtain ⟨f,he,hf,hs⟩ := m.equivariant_harmonic_map p ωS
  obtain ⟨act,model⟩ := ha
  exact ⟨f,hs.reduction he act model,he,hf,hs.harmonic he act model,fun _ => rfl⟩

theorem exists_harmonic_reduction (ha : m.HasAction) :
    ∃ r : m.SmoothReduction, r.Harmonic := by
  obtain ⟨ωS,hωS⟩ := K.kahler
  obtain ⟨p⟩ := L.G.analyticPresentation
  obtain ⟨_,r,_,_,hr,_⟩ := m.realization_of_monodromy p
    ⟨hωS.realForm,hωS.realForm_isKahler⟩ ha
  exact ⟨r,hr⟩

def harmonicReduction (ha : m.HasAction) : m.SmoothReduction :=
  (m.exists_harmonic_reduction ha).choose

theorem harmonicReduction_harmonic (ha : m.HasAction) : (m.harmonicReduction ha).Harmonic :=
  (m.exists_harmonic_reduction ha).choose_spec

def harmonicSplitting (ha : m.HasAction) : Splitting.{0,0} L :=
  (m.harmonicReduction ha).splitting (m.harmonicReduction_harmonic ha)

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
