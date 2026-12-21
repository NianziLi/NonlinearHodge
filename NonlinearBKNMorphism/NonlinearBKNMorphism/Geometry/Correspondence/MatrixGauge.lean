import NonlinearBKNMorphism.Geometry.Correspondence.MatrixReduction
import NonlinearBKNMorphism.Geometry.Correspondence.SheetReduction

/-!
# Smooth equivariant reductions on the matrix model

Smoothness of the reduction means the coset map admits smooth local
representatives upstairs. The connection, its curvature, the induced
metric and both atlases are determined by this input and the model
Hamiltonian action.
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

@[instance_reducible] private def cosetActionOfSubgroup {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance cosetAction : MulAction L.G.Points (L.G.Points ⧸ m.group) :=
  cosetActionOfSubgroup _

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
abbrev ambient (L : ReductiveOfKahlerType K) := MatrixModel.Model.{u} L.G
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)

theorem matrixHausdorff : T2Space G := inferInstanceAs (T2Space L.G.MatrixCarrier)

theorem subgroupInjective : Function.Injective (D m.algebra E m.group.subtype 1) := by
  let _ := MatrixModel.realLie.{u} L.G
  apply injective_mfderiv_one m.group.subtype Subtype.val_injective
    (m.inclusion.mdifferentiable (by simp))
  intro k
  have hl : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : G => k.val * y) :=
    contMDiff_const.mul contMDiff_id
  exact hl.mdifferentiable (by simp) _

theorem conjugation :
    CompactConjugation (LinearMap.range (D m.algebra E m.group.subtype 1).toLinearMap) := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  have hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action m.form) := by
    rw [← sameStabilizer L m.form]
    exact m.compact
  exact ReductionData.compact_conjugation (MatrixModel.coordinates.{u} L.G) m.inclusion hr

/-- Equivariance and smoothness of the orbit map, and the model
Hamiltonian action. There are no total-space fields in this input. -/
structure SmoothReduction where
  orbit : PathCover K → G ⧸ m.group
  equivariant : ∀ γ : K.PiOne, ∀ p : PathCover K, orbit (γ • p) = L.ρ γ • orbit p
  smooth : ∀ p : PathCover K, ∃ g : PathCover K → G, ∀ᶠ q in 𝓝 p,
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g q ∧ QuotientGroup.mk (g q) = orbit q
  action : HamiltonianAction m.group m.algebra Y V
  model : ∀ y v w, action.form y v w = (m.form.eval (y,v,w)).im

namespace SmoothReduction
variable {m} (r : m.SmoothReduction)

theorem gauges (s : S) : ∃ d : SheetGauge L m.form r.orbit E, s ∈ d.U := by
  obtain ⟨p,rfl⟩ := onto K s
  obtain ⟨g,hg⟩ := r.smooth p
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hg
  refine ⟨{
    p := p
    U := (branch p).source ∩ (branch p) ⁻¹' U
    openU := (branch p).isOpen_inter_preimage ho
    source := Set.inter_subset_left
    g := g ∘ branch p
    smooth := fun t ht => (hU ht.2).1.comp t (branch_smooth ℝ p ht.1)
    metric := ?_ },mem_branch p,?_⟩
  · intro t ht
    unfold HarmonicReduction.family
    rw [← (hU ht.2).2]
    rfl
  · change branch p (endpoint p) ∈ U
    rw [center]
    exact hp

variable [Nonempty L.Y.carrier]

def data : ReductionData L m.form r.orbit r.equivariant (Z := m.algebra) := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  let _ := matrixHausdorff (L := L)
  exact SheetGauge.data r.equivariant r.gauges m.inclusion m.subgroupInjective
    m.conjugation r.action r.model

theorem localConnection : r.data.HasLocalConnection := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  let _ := matrixHausdorff (L := L)
  let _ := smoothGroupAction L (MatrixModel.coordinates.{u} L.G)
  exact SheetGauge.hasLocalConnection r.equivariant r.gauges m.inclusion m.subgroupInjective
    m.conjugation r.action r.model (inverseOrbitHol L (MatrixModel.coordinates.{u} L.G))

def charts : Chart.Cover r.data.associated :=
  r.localConnection.cover m.kahler

theorem cartan : r.data.CartanCharts m.kahler r.charts :=
  r.localConnection.cartan m.kahler r.charts

abbrev metric := r.data.metric m.kahler r.charts

abbrev connection := r.data.connection m.kahler r.charts

theorem metric_in_lift (p : PathCover K) (y : Y) (v w : V) :
    r.metric.omegaRel.form ((atlas K).point L p y)
      ((development K L).vf p y v) ((development K L).vf p y w) =
      ((HarmonicReduction.family m.form r.orbit p).eval (y,v,w)).im :=
  r.data.metric_in_lift m.kahler r.charts p y v w

theorem closed_inducing :
    Subfibrations.SmoothTwo r.charts.form ∧ Subfibrations.ClosedTwo r.charts.form ∧
    Bochner.Induces r.metric r.connection (fun x => Hamiltonian.bilinear (Global.val r.charts.form x)) ∧
    Hamiltonian.PreservesFiberForm r.metric r.connection :=
  r.data.closed_inducing m.kahler r.charts

/-- The trace and commutator equations on each complex line. -/
def Harmonic : Prop :=
  r.data.LineEquations m.kahler r.charts r.cartan E

def reduction (h : r.Harmonic) : m.Reduction where
  orbit := r.orbit
  equivariant := r.equivariant
  data := r.data
  charts := r.charts
  cartan := r.cartan
  harmonic := h

/-- No connection, curvature, local operator or chart is supplied here. -/
def splitting (h : r.Harmonic) : Splitting.{u,u} L :=
  (r.reduction h).splitting

end SmoothReduction
end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
