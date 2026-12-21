import NonlinearBKNMorphism.Geometry.Linearization.FanoFlatTangent
import NonlinearBKNMorphism.Geometry.Linearization.FanoHiggsTangent

/-!
The two individual linearizations and the simultaneous signed harmonic
linearization on the same vertical tangent family. No additional
hypotheses beyond the original section criterion are used.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 3800000
open ProjectiveMonodromy

open ComplexFiberBundle.Geometry.HarmonicMetrics

open HarmonicMetric HarmonicMetric.VerticalDet

set_option synthInstance.maxHeartbeats 350000
set_option maxSynthPendingDepth 6

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]

local notation "B" => K.S.model
local notation "V" => L.Y.model
local notation "P₀" => monodromyBundle L

variable {Ω : Subfibrations.TwoForm K.S.model K.S.carrier}
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (h : HilbertModel L.Y.model)

namespace Splitting

variable (s : Splitting.{0,0} L) (X : Realization s.reduction)


/-- The two implications use just their respective section hypotheses.
The full Fano conclusion retains the signed simultaneous correspondence. -/
def LinearizedSections : Prop :=
  let _ := h.aligned
  ∃ (C : BaseCover (dolbeaultJ P₀ s.dolbeault)) (hC : C.toCover.Smooth),
    FanoConclusion s.g s.partialOperator s.dolbeault s.θ s.θbar
      (realConnection L) C hC hΩ ∧
    ∀ u : SmoothSection B V (P₀).f,
      (IsFlat u (realConnection L) ↔ ∃ hu : X.HiggsAlong u,
        twoDegree Ω hΩ (s.sectionLine h X C hC u hu).c₁ = 0) ∧
      (IsFlat u (realConnection L) → FlatLinearization (P := P₀) u (realConnection L)) ∧
      ∀ hu : X.HiggsAlong u, s.HiggsLinearization h X C hC u hu

theorem linearized_sections (hf : s.FanoSections hΩ h X) : s.LinearizedSections hΩ h X := by
  let _ := h.aligned
  obtain ⟨C,hC,hg,hw⟩ := s.fano_higgs_section hΩ h X hf
  exact ⟨C,hC,hg,fun u => ⟨(hw u).1, fun hu => hg.flat_linearization hu, (hw u).2⟩⟩

theorem linearizedSections_iff : s.LinearizedSections hΩ h X ↔ s.FanoSections hΩ h X := by
  refine ⟨?_, s.linearized_sections hΩ h X⟩
  rintro ⟨C,hC,hg,hw⟩
  exact ⟨C,hC,hg,fun u => (hw u).1⟩

end Splitting
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
