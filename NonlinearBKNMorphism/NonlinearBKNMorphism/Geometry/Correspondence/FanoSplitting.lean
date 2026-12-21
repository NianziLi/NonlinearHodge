import NonlinearBKNMorphism.Geometry.Correspondence.FanoHarmonic
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyExistence

/-!
# The Fano section theorem for the path quotient

The two quotient operators, the fiber metric, and the Higgs fields all
come from the same harmonic splitting of the given flat connection.
The Einstein condition is read on fiber slices of the complex atlas
adapted to that splitting.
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

open HarmonicMetric

universe u v
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 3400000
open ProjectiveMonodromy
open Coupling.Global GeometricData



set_option synthInstance.maxHeartbeats 350000
set_option maxSynthPendingDepth 6

/-- A choice of Hilbert norm in the vertical model, compatible with the
specified norm and scalar multiplication of the complex atlas. -/
structure HilbertModel (V : Type u) [NormedAddCommGroup V] [N : NormedSpace ℂ V] where
  metric : InnerProductSpace ℂ V
  compatible : metric.toNormedSpace = N

/-- Preserve the original normed-space instance definitionally. -/
@[instance_reducible] def HilbertModel.aligned {V : Type u} [NormedAddCommGroup V] [N : NormedSpace ℂ V]
    (h : HilbertModel V) : InnerProductSpace ℂ V where
  toNormedSpace := N
  toInner := h.metric.toInner
  norm_sq_eq_re_inner := h.metric.norm_sq_eq_re_inner
  conj_inner_symm := h.metric.conj_inner_symm
  add_left := h.metric.add_left
  smul_left := by
    obtain ⟨m,hm⟩ := h
    subst N
    exact m.smul_left

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]

local notation "B" => K.S.model

namespace Splitting

variable (c : Splitting.{u,v} L)

abbrev dolbeault := RealConnection.quotientDbar (monodromyBundle L) c.H
abbrev partialOperator := RealConnection.quotientPartial (monodromyBundle L) c.H

/-- The two total complex structures coincide in the original smooth
real tangent spaces. -/
theorem dolbeault_eq : inducedJ (monodromyBundle L) c.H = dolbeaultJ (monodromyBundle L) c.dolbeault :=
  inducedJ_eq_dolbeault c.H c.dolbeault (RealConnection.inducesDbar (monodromyBundle L) c.H)

variable (h : HilbertModel L.Y.model)
    (C : BaseCover (dolbeaultJ (monodromyBundle L) c.dolbeault)) (hC : C.toCover.Smooth)
    (l : ℝ)

/-- The fiber Einstein equation in actual coordinates on the quotient. -/
def Einstein : Prop :=
  let _ := h.aligned
  VerticalDet.Einstein C hC c.g l

/-- The statement uses the determinant of the pulled-back vertical
tangent and the original monodromy flat connection. -/
def Fano : Prop :=
  let _ := h.aligned
  FanoConclusion c.g c.partialOperator c.dolbeault c.θ c.θbar
    (realConnection L) C hC K.exists_closedHermitian.choose_spec.1

theorem fano [Nontrivial c.model] (hl : 0 < l) (ke : c.Einstein h C hC l)
    (hn : 0 < Module.finrank ℂ B) : c.Fano h C hC := by
  let _ := h.aligned
  let _ := K.compact
  have hr := fun x => (c.axes x).harmonic_iff.mpr (c.harmonic x)
  have hf : FlatConnection (P := (monodromyBundle L))
      (totalConnection (monodromyBundle L) c.H c.θ c.θbar c.charts.conjugate) := by
    have he : totalConnection (monodromyBundle L) c.H c.θ c.θbar c.charts.conjugate =
        realConnection L := c.reduction.total
    rw [he]
    exact flat L
  have hc := fano_adapted_axes C hC l hl (show VerticalDet.Einstein C hC c.g l from ke)
    (RealConnection.inducesPartial (monodromyBundle L) c.H) (RealConnection.inducesDbar (monodromyBundle L) c.H)
    K.exists_closedHermitian.choose_spec.1 K.exists_closedHermitian.choose_spec.2
    c.axes c.parallel c.equivariant c.vertical c.preserves hr hn hf
  have he : totalConnection (monodromyBundle L) c.H c.θ c.θbar c.charts.conjugate =
      realConnection L := c.reduction.total
  unfold Fano
  rw [← he]
  exact hc

end Splitting

namespace MatrixMetric

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    (m : MatrixMetric L) (ha : m.HasAction)

/-- Apply the degree criterion and signed harmonic linearization directly
to the Donaldson–Corlette reduction of the given monodromy. -/
theorem fano [Nontrivial L.Y.model] (h : HilbertModel L.Y.model)
    (C : BaseCover (dolbeaultJ (monodromyBundle L) (m.harmonicSplitting ha).dolbeault))
    (hC : C.toCover.Smooth)
    (l : ℝ) (hl : 0 < l) (ke : (m.harmonicSplitting ha).Einstein h C hC l)
    (hn : 0 < Module.finrank ℂ K.S.model) :
    (m.harmonicSplitting ha).Fano h C hC := by
  let _ : Nontrivial (m.harmonicSplitting ha).model :=
    (inferInstance : Nontrivial L.Y.model)
  exact (m.harmonicSplitting ha).fano h C hC l hl ke hn

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
