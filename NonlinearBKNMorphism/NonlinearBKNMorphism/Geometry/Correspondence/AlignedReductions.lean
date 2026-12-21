import NonlinearBKNMorphism.Geometry.Correspondence.PresentationAction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FaithfulHiggsFunctor

/-!
# One reduction for the holomorphic and the smooth descriptions

The unitary frames determining the Simpson germs and the Cartan
coefficients of the suspension come from the same map of path covers.
The comparison is valid on every local sheet and for every representing
frame, including away from its center.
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

open ComplexFiberBundle.Geometry.HarmonicMetrics

def SmoothReduction.Aligned {m : MatrixMetric L} (r : m.SmoothReduction)
    (R : HiggsGerms.Reduction L) : Prop :=
  ∀ b x τ α, R.represents b x τ α →
    ∃ g : B → G, MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g x ∧
      (∀ᶠ z in 𝓝 x, QuotientGroup.mk (g z) = r.orbit (K.toPaths.symm (τ z))) ∧
      ∀ v, R.p.differential (m.coefficient g x v) = -(α x v)

variable [Nonempty L.Y.carrier]

theorem exists_aligned (ha : m.HasAction) (ωS : HiggsGerms.Form K.S) :
    ∃ (R : HiggsGerms.Reduction L) (r : m.SmoothReduction),
      R.p = p ∧ R.ωS = ωS ∧ R.ωY = ⟨m.kahler.realForm,m.kahler.realForm_isKahler⟩ ∧
      HiggsGerms.FromMetric L R ∧ r.Harmonic ∧ r.Aligned R := by
  let _ := K.connected
  let _ := K.compact
  let _ := K.pathAction
  let _ := K.pathAction_continuous
  let _ := K.pathsSimplyConnected
  let _ := p.connected L.connected
  let _ := L.analyticAction p
  let _ := L.analyticFaithful p
  let η : HiggsGerms.Form L.Y := ⟨m.kahler.realForm,m.kahler.realForm_isKahler⟩
  have hk := m.presented_compact p
  have h := L.analyticSimpsonCorrespondence p ωS η hk
  obtain ⟨_,_,_,ωXS,hω,hs,_⟩ := h
  have hcert := hs
  obtain ⟨f,⟨hf,heq,hflat,hu,U,c,l,hi,hsplit,hg⟩,_⟩ := hs
  let _ : ChartedSpace U (m.presentedGroup p) := c
  let _ : LieGroup 𝓘(ℝ,U) ∞ (m.presentedGroup p) := l
  have hsheets := m.harmonic_sheets p (L.analyticReductive p) hk ωS.property hf heq
  obtain ⟨act,model⟩ := ha
  refine ⟨@HiggsGerms.Reduction.mk K L p ωS η hk.1 f hf heq U c l hi hsplit ?_,
    hsheets.reduction heq act model,rfl,rfl,rfl,⟨hk,ωXS,hω,hcert,hflat,hu⟩,
    hsheets.harmonic heq act model,?_⟩
  · intro b x hx τ ht
    obtain ⟨⟨a,has,hae⟩,hlocal⟩ := (hg b x hx).2 τ ht
    refine ⟨⟨a,has,hae.mono fun _ h' => ((hu _ _).mp h').symm⟩,?_⟩
    intro a hunit
    obtain ⟨hc,ho,_⟩ := hlocal a ⟨hunit.1,hunit.2.mono fun _ h' => (hu _ _).mpr h'.symm⟩
    refine ⟨hc,?_⟩
    intro c hc σ hσ a₂ h₂
    exact ho c hc σ hσ a₂ h₂.1.self_of_nhds (h₂.2.mono fun _ h' => (hu _ _).mpr h'.symm)
  · rintro b x τ _ ⟨_,_,a,ha,rfl⟩
    have hd := ha.1.self_of_nhds
    refine ⟨p.e.symm ∘ a,((p.backward_smooth _).comp x hd).mdifferentiableAt (by simp),?_,?_⟩
    · exact ha.2.mono fun _ hw => congrArg (m.pullCoset p) hw
    · intro v
      exact m.coefficient_localAlpha p U hi hsplit (hd.mdifferentiableAt (by simp)) v

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
