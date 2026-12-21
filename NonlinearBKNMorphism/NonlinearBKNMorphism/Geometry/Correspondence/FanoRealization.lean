import NonlinearBKNMorphism.Geometry.Correspondence.FanoMonodromy
import NonlinearBKNMorphism.Geometry.Correspondence.RealizationCover
import NonlinearBKNMorphism.Geometry.Correspondence.MatchedHodge

/-!
# Fano sections of the holomorphic Simpson realization

The section criterion uses holomorphicity and the Higgs field on the
analytic object. The same identification gives the determinant on each
such section and the signed harmonic linearization of flat sections.
All degrees may be calculated with any closed Kähler form on the base.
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

namespace Realization

variable {c : Reduction.{0,0} L} (X : Realization c)
    (u : SmoothSection K.S.model L.Y.model (monodromyBundle L).f)

/-- A section in the analytic object, written under its prescribed
identification with the differentiable suspension. -/
def HiggsAlong : Prop :=
  (∀ s, X.obj.projection (X.e (u.map s)) = s) ∧
  MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,X.obj.total.model) (fun s : K.S.carrier => X.e (u.map s)) ∧
  ∀ s v, X.obj.theta (X.e (u.map s)) v = 0

theorem higgsAlong_iff : X.HiggsAlong u ↔
    IsHiggsSection P₀ u (RealConnection.quotientDbar P₀ c.H) c.θ := by
  rw [X.section_iff]
  exact ⟨fun h => h.2,fun h => ⟨fun s => (X.projects _).trans (u.right s),h⟩⟩

end Realization

variable {Ω : Subfibrations.TwoForm K.S.model K.S.carrier}
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (dΩ : Subfibrations.ClosedTwo Ω)
    (h : HilbertModel L.Y.model)

namespace Splitting

variable (s : Splitting.{0,0} L) (X : Realization s.reduction)

/-- The determinant belongs to the Higgs section in the holomorphic
realization. It is constructed with the vertical tangent transition maps. -/
def sectionLine (C : BaseCover (dolbeaultJ (monodromyBundle L) s.dolbeault))
    (hC : C.toCover.Smooth)
    (u : SmoothSection B V (P₀).f) (hu : X.HiggsAlong u) : Bochner.Line.Atlas B K.S.carrier :=
  let _ := h.aligned
  adaptedDet C hC s.g u ((X.higgsAlong_iff u).mp hu)

/-- The signed linearization and the section criterion, on one common
projection atlas. -/
def FanoSections : Prop :=
  let _ := h.aligned
  ∃ (C : BaseCover (dolbeaultJ P₀ s.dolbeault)) (hC : C.toCover.Smooth),
    FanoConclusion s.g s.partialOperator s.dolbeault s.θ s.θbar
      (realConnection L) C hC hΩ ∧
    ∀ u : SmoothSection B V (P₀).f,
      IsFlat u (realConnection L) ↔ ∃ hu : X.HiggsAlong u,
        twoDegree Ω hΩ (s.sectionLine h X C hC u hu).c₁ = 0

include dΩ in
theorem fano_sections [Nontrivial s.model]
    (C : BaseCover (dolbeaultJ P₀ s.dolbeault)) (hC : C.toCover.Smooth)
    (l : ℝ) (hl : 0 < l) (ke : s.Einstein h C hC l)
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
    exact fano_adapted_axes C hC l hl (show VerticalDet.Einstein C hC s.g l from ke)
      (RealConnection.inducesPartial P₀ s.H) (RealConnection.inducesDbar P₀ s.H)
      hΩ dΩ s.axes s.parallel s.equivariant s.vertical s.preserves hr hn hf
  refine ⟨C,hC,hc,fun u => (hc u).1.trans ?_⟩
  exact ⟨fun ⟨hu,hd⟩ => ⟨(X.higgsAlong_iff u).mpr hu,hd⟩,
    fun ⟨hu,hd⟩ => ⟨(X.higgsAlong_iff u).mp hu,hd⟩⟩

end Splitting

namespace MatrixMetric

variable [Nontrivial L.Y.model] (m : MatrixMetric L)

include dΩ in
theorem fano_of_realization
    (r : m.SmoothReduction) (hr : r.Harmonic)
    (X : Realization (r.splitting hr).reduction) (hX : X.Smooth)
    (l : ℝ) (hl : 0 < l) (ke : m.Einstein h l)
    (hn : 0 < Module.finrank ℂ B) :
    (r.splitting hr).FanoSections hΩ h X := by
  obtain ⟨C,hC⟩ := X.exists_dolbeault_cover hX
  let _ : Nontrivial (r.splitting hr).model := (inferInstance : Nontrivial L.Y.model)
  exact (r.splitting hr).fano_sections hΩ dΩ h X C hC l hl
    (m.einstein_on_quotient h r hr l ke C hC) hn

include dΩ in
/-- The Cartan metric and holomorphic Simpson object here are built
from the same equivariant harmonic map. -/
theorem fano_matched (ha : m.HasAction) (ωS : HiggsGerms.Form K.S) (A : HiggsGerms.Sheets K)
    (l : ℝ) (hl : 0 < l) (ke : m.Einstein h l) (hn : 0 < Module.finrank ℂ B) :
    let X := m.matched ha ωS
    X.splitting.FanoSections hΩ h (X.realization A) := by
  let X := m.matched ha ωS
  exact m.fano_of_realization hΩ dΩ h X.r X.harmonic (X.realization A)
    (X.smooth A) l hl ke hn

/-- Use the given Kähler tensor of the base both for Donaldson–Corlette
and for the exterior degree on the holomorphic section. -/
theorem fano_kahler (ha : m.HasAction) {κ : SuspendedMetric.Tensor K.S}
    (hk : SuspendedMetric.Kahler K.S κ) (A : HiggsGerms.Sheets K)
    (l : ℝ) (hl : 0 < l) (ke : m.Einstein h l) (hn : 0 < Module.finrank ℂ B) :
    let X := m.matched ha ⟨hk.realForm,hk.realForm_isKahler⟩
    X.splitting.FanoSections hk.hermitian_form h (X.realization A) :=
  m.fano_matched hk.hermitian_form hk.closedTwo h ha
    ⟨hk.realForm,hk.realForm_isKahler⟩ A l hl ke hn

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
