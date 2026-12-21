import NonlinearBKNMorphism.Geometry.Linearization.SectionHiggsDet
import NonlinearBKNMorphism.Geometry.Correspondence.FanoRealization

/-!
The positive Higgs linearization for every Higgs section in the
holomorphic realization. Its determinant is the exact transition
cocycle used by the degree criterion.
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
set_option maxHeartbeats 800000
open ProjectiveMonodromy

open ComplexFiberBundle.Geometry.HarmonicMetrics

open HarmonicMetric HarmonicMetric.VerticalDet

set_option synthInstance.maxHeartbeats 100000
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


variable (C : BaseCover (dolbeaultJ (monodromyBundle L) s.dolbeault)) (hC : C.toCover.Smooth)
    (u : SmoothSection K.S.model L.Y.model (monodromyBundle L).f) (hu : X.HiggsAlong u)

include hC in
theorem section_integrable : (realHiggs P₀ s.θ).Integrable C.toCover := by
  have hr := fun x => (s.axes x).harmonic_iff.mpr (s.harmonic x)
  have hJ := s.dolbeault_eq
  have h := HolomorphicAxes.integrable (E := B × V) s.axes hr
  rw [hJ] at h
  exact h C.toCover hC

/-- The determinant frame from the degree criterion is the determinant
of the actual vector bundle frame. The arguments are reversed since
the determinant cocycle reads the frame at q in the frame at p. -/
def HiggsLinearization : Prop :=
  let _ := h.aligned
  let hθ := s.section_integrable C hC
  let h₁ := (X.higgsAlong_iff u).mp hu
  let F := C.sectionFrames hC hθ u h₁
  C.SectionHiggsStructure hC hθ u h₁ ∧
    ∀ p q x, x ∈ F.source p → x ∈ F.source q →
      (s.sectionLine h X C hC u hu).g p q x =
        LinearMap.det (F.core.coordChange q p x).toLinearMap

theorem higgs_linearization : s.HiggsLinearization h X C hC u hu := by
  let _ := h.aligned
  let hθ := s.section_integrable C hC
  let h₁ := (X.higgsAlong_iff u).mp hu
  exact ⟨C.sectionHiggs_structure hC hθ u h₁, sectionHiggs_det C hC s.g u h₁ hθ⟩

theorem fano_higgs_section (hf : s.FanoSections hΩ h X) :
    let _ := h.aligned
    ∃ (R : BaseCover (dolbeaultJ P₀ s.dolbeault)) (hR : R.toCover.Smooth),
      FanoConclusion s.g s.partialOperator s.dolbeault s.θ s.θbar
        (realConnection L) R hR hΩ ∧
      ∀ w : SmoothSection B V (P₀).f,
        (IsFlat w (realConnection L) ↔ ∃ hw : X.HiggsAlong w,
          twoDegree Ω hΩ (s.sectionLine h X R hR w hw).c₁ = 0) ∧
        ∀ hw : X.HiggsAlong w, s.HiggsLinearization h X R hR w hw := by
  obtain ⟨R,hR,hr,hf⟩ := hf
  exact ⟨R,hR,hr,fun w => ⟨hf w,s.higgs_linearization h X R hR w⟩⟩

end Splitting
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
