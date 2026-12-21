import NonlinearBKNMorphism.Geometry.Correspondence.PresentationOrbit
import NonlinearBKNMorphism.Geometry.Correspondence.TranslatedEquations
import NonlinearBKNMorphism.Geometry.Correspondence.SheetLiftGerm
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationSmooth

/-!
# Passing from unitary frames to the suspension

Use local representatives on the path cover of the harmonic map
theorem. Their images under the inverse group isomorphism supply
all lifts, including those on the translated axes.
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

open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
local notation "K₀" => presentedGroup m p

/-- The property of local representatives used on the original sheets. -/
def SheetEquations (f : K.Paths → H ⧸ K₀) : Prop :=
  ∀ b : S, ∀ z ∈ (chartAt B b).target, ∀ τ : B → K.Paths,
    (∀ᶠ w in 𝓝 z, ContinuousAt τ w ∧ Total.point (τ w) = (chartAt B b).symm w) →
    ∃ a : B → H, (∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ a w) ∧
      (∀ᶠ w in 𝓝 z, QuotientGroup.mk (a w) = f (τ w)) ∧ m.Equations (p.e.symm ∘ a) z

variable {p m} {f : K.Paths → p.G.carrier ⧸ m.presentedGroup p}

theorem SheetEquations.pull (h : m.SheetEquations p f) (b : S) (z : B)
    (hz : z ∈ (chartAt B b).target) (τ : B → K.Paths)
    (ht : ∀ᶠ w in 𝓝 z, ContinuousAt τ w ∧ Total.point (τ w) = (chartAt B b).symm w) :
    ∃ a : B → G, (∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ a w) ∧
      (∀ᶠ w in 𝓝 z, QuotientGroup.mk (a w) = m.pullCoset p (f (τ w))) ∧ m.Equations a z := by
  obtain ⟨a,ha,he,hm⟩ := h b z hz τ ht
  refine ⟨p.e.symm ∘ a,?_,?_,hm⟩
  · exact ha.mono fun w hw => (p.backward_smooth _).comp w hw
  · exact he.mono fun w hw => congrArg (m.pullCoset p) hw

def SheetEquations.reduction (h : m.SheetEquations p f)
    (hf : let _ := K.pathAction
          ∀ (γ : K.Loops) (q : K.Paths), f (γ • q) = L.analyticMonodromy p γ • f q)
    (act : HamiltonianAction m.group m.algebra Y V)
    (model : ∀ y v w, act.form y v w = (m.form.eval (y,v,w)).im) :
    m.SmoothReduction where
  orbit q := m.pullCoset p (f (K.toPaths q))
  equivariant γ q := by
    let _ := K.pathAction
    rw [toPaths_smul,hf,m.pullCoset_monodromy]
  smooth := smooth_of_liftGerm E (m.pullCoset p ∘ f) (by
    intro b z hz τ ht
    obtain ⟨a,ha,he,_⟩ := h.pull b z hz τ ht
    exact ⟨a,ha,he⟩)
  action := act
  model := model

theorem SheetEquations.harmonic
    (h : m.SheetEquations p f)
    (hf : let _ := K.pathAction
          ∀ (γ : K.Loops) (q : K.Paths), f (γ • q) = L.analyticMonodromy p γ • f q)
    (act : HamiltonianAction m.group m.algebra Y V)
    (model : ∀ y v w, act.form y v w = (m.form.eval (y,v,w)).im)
    [Nonempty L.Y.carrier] :
    (h.reduction hf act model).Harmonic := by
  apply SmoothReduction.harmonic_of_gauges
  intro x s hs
  let o := Axes.origin L x
  let τ := fun t => K.toPaths (slicePath L x (t - o))
  obtain ⟨a,ha,he,hm⟩ := h.pull ((atlas K).project L x) (o + s) hs.1.1 τ
    (slicePath_liftGerm L x hs)
  refine ⟨fun t => a (o + t),m.equations_shift o s ha hm,?_⟩
  have ho : ContinuousAt (fun t : B => o + t) s := continuousAt_const.add continuousAt_id
  filter_upwards [ho.eventually (ha.and he)] with t ht
  have ht' : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (fun t : B => o + t) t :=
    (differentiableAt_const o |>.add differentiableAt_id).mdifferentiableAt
  refine ⟨(ht.1.mdifferentiableAt (by simp)).comp t ht',?_⟩
  change QuotientGroup.mk (a (o + t)) = m.pullCoset p (f (K.toPaths (slicePath L x t)))
  have hc : τ (o + t) = K.toPaths (slicePath L x t) := by simp only [τ,add_sub_cancel_left]
  exact ht.2.trans (congrArg (m.pullCoset p ∘ f) hc)

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
