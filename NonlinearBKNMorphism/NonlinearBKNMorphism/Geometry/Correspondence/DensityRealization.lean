import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoDensity
import NonlinearBKNMorphism.Geometry.Correspondence.FanoRealization

/-!
# Invariant determinant metrics and the holomorphic suspension

A smooth invariant correction of the fiber volume with positive
anticanonical curvature suffices for the full section criterion.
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
    (dΩ : Subfibrations.ClosedTwo Ω)
    (h : HilbertModel L.Y.model)

namespace Splitting

variable (s : Splitting.{0,0} L) (X : Realization s.reduction)

include dΩ in
theorem fano_density_sections [Nontrivial s.model]
    (C : BaseCover (dolbeaultJ P₀ s.dolbeault)) (hC : C.toCover.Smooth)
    (w : CoverAtlas.Space (atlas K) L → ℝ) (hw : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ w)
    (hpar : ∀ x a, Global.D (B × V) ℝ w x (s.H.lift x a) = 0)
    (hinv : ∀ x a, Global.D (B × V) ℝ w x
      (realVertical P₀ x (Hamiltonian.intrinsic s.θ s.θbar x a)).val = 0)
    (l : ℝ) (hl : 0 < l)
    (ke : let _ := h.aligned; VerticalDet.PositiveDensity C hC s.g w l)
    (hn : 0 < Module.finrank ℂ B) : s.FanoSections hΩ h X := by
  let _ := h.aligned
  let _ := K.compact
  have hr := fun x => (s.axes x).harmonic_iff.mpr (s.harmonic x)
  have he : totalConnection P₀ s.H s.θ s.θbar s.charts.conjugate =
      realConnection L := s.reduction.total
  have hf : FlatConnection (P := P₀)
      (totalConnection P₀ s.H s.θ s.θbar s.charts.conjugate) := by
    rw [he]
    exact flat L
  have hc : FanoConclusion s.g s.partialOperator s.dolbeault s.θ s.θbar
      (realConnection L) C hC hΩ := by
    rw [← he]
    exact fano_density_axes C hC w hw hpar hinv l hl
      (show VerticalDet.PositiveDensity C hC s.g w l from ke)
      (RealConnection.inducesPartial P₀ s.H) (RealConnection.inducesDbar P₀ s.H)
      hΩ dΩ s.axes s.parallel s.equivariant s.vertical s.preserves hr hn hf
  refine ⟨C,hC,hc,fun u => (hc u).1.trans ?_⟩
  exact ⟨fun ⟨hu,hd⟩ => ⟨(X.higgsAlong_iff u).mpr hu,hd⟩,
    fun ⟨hu,hd⟩ => ⟨(X.higgsAlong_iff u).mp hu,hd⟩⟩

end Splitting

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
