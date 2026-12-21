import NonlinearBKNMorphism.Geometry.Correspondence.PresentationAlpha
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationLifts
import NonlinearBKNMorphism.Geometry.Correspondence.GramEquations
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicQuotientIndependence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SmoothUnitarySections

/-!
# The harmonic quotient equation implies the principal equations

Use the Siu identity on the universal cover from the first paper.
The unitary representation is only a test representation. Injectivity
of its derivative returns both identities to the original Lie algebra.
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
local notation "S₁" => ComplexManifold.carrier (KahlerBase.S K)



open NzLean.NonlinearHarmonicMetrics Definition515
variable (p : L.G.AnalyticPresentation)

local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => ComplexManifold.model (ReductiveGroup.AnalyticPresentation.G p)
local notation "H" => ComplexManifold.carrier (ReductiveGroup.AnalyticPresentation.G p)


open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil)

attribute [local instance] MatrixMetric.gramTopology MatrixMetric.gramModule MatrixMetric.gramCModule
local instance indCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := chartedSpaceSelf _

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000
set_option maxSynthPendingDepth 6

local notation "K₀" => presentedGroup m p

theorem harmonic_sheets
    (hG : IsComplexReductive A H) (hK : CompactRealFormVelocity p.G K₀)
    {ωS : S₁ → SmoothHomotopyPrimitive.Bil B} (hωS : IsKahler ωS)
    {f : K.Paths → H ⧸ K₀}
    (hf : harmonicOnQuotient K.S p.G Total.point ωS K₀ f)
    (he : let _ := K.pathAction
          ∀ (γ : K.Loops) (q : K.Paths), f (γ • q) = L.analyticMonodromy p γ • f q) :
    m.SheetEquations p f := by
  let _ := K.pathAction
  let _ := K.pathAction_continuous
  let _ := K.compact
  let _ := p.connected L.connected
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  obtain ⟨U,c,b,hi,hsplit⟩ := compactForm_of_velocity p.G K₀ hG hK
  obtain ⟨n,ρ,T,hρ,hρK,hT,hinj⟩ := unitaryDifferential p.G hG K₀ hK.1
  intro y z hz τ ht
  obtain ⟨a,ha,ea⟩ := smooth_representative K.S p.G K.pathCover.1
    (LiftedSource.base_smooth (S := K.S) hωS) (fun _ _ _ => rfl) hf hz ht
  refine ⟨a,ha,ea,?_⟩
  have hv := (quotient_gram_siu K.S p.G K₀ U hsplit hi ρ hρK hρ T hT
    K.pathCover.1 K.pathCover.2 K.pathDeck.1.1 K.pathDeck.1.2
    (L.analyticMonodromy p) hωS hf he).1 y z hz τ ht
  have hm := harmonic_gram K.S p.G K.pathCover.1
    (LiftedSource.base_smooth (S := K.S) hωS) (fun _ _ _ => rfl)
    K₀ ρ hρK hρ T hT U hi hsplit hf hz ht
  let Γ := T.comp (AnalyticPresentation.differential.{0} p).toContinuousLinearMap
  have hiΓ : Function.Injective Γ := hinj.comp p.differential.injective
  have hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ (p.e.symm ∘ a) z :=
    (p.backward_smooth _).comp z ha.self_of_nhds
  refine m.equations_of_gram Γ hiΓ hg hm.1 hm.2.1
    (Eventually.of_forall fun t => (hm.2.2.1 t).2.1) hv ?_
  filter_upwards [ha,ea.eventually_nhds] with t hat eat
  intro v
  have hb := gram_in_frame K.S p.G K₀ U hsplit hi ρ hρK hρ T hT hat eat v
  refine hb.trans ?_
  change _ = T (p.differential (dualForm m.conjugation.realLinear (p.e.symm ∘ a) t v))
  rw [m.dualForm_localAlpha p hK U hi hsplit (hat.mdifferentiableAt (by simp)),map_smul]

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
