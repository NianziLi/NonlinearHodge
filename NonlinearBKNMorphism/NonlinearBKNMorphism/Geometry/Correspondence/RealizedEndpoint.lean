import NonlinearBKNMorphism.Geometry.Correspondence.RealizedHiggs
import NonlinearBKNMorphism.Geometry.Correspondence.AxesCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionReduction
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionFunctor

/-!
# The harmonic path quotient as an object of the Higgs category

The lift of an admissible map is the original map on representatives.
The projection, submersion, holomorphic field and commutation properties
follow from the harmonic equations in a smooth complex atlas.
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
set_option maxHeartbeats 1200000
open ProjectiveMonodromy
open Coupling.Global GeometricData
open ComplexCoordinates CategoryTheory

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def Reduction.realization (c : Reduction.{0,0} L)
    (C : Cover (inducedJ (monodromyBundle L) c.H).endomorphism E)
    (h : (realHiggs (monodromyBundle L) c.θ).Integrable C) : Realization c where
  obj := Realized.object C (realHiggs (monodromyBundle L) c.θ) (realHorizontal (monodromyBundle L) c.H) h
  e := C.identify
  projects _ := rfl
  regular := C.identify_mdifferentiable
  inverse := C.inverse_mdifferentiable
  complex := C.identify_complex
  field _ _ := rfl

variable [CompactSpace L.Y.carrier] (a : Splitting.{0,0} L)
    (C : Cover (inducedJ (monodromyBundle L) a.H).endomorphism E)
    (h : C.Smooth)

omit [FiniteDimensional ℂ E] [CompactSpace L.Y.carrier] in
include h in
theorem Splitting.integrable : (realHiggs (monodromyBundle L) a.θ).Integrable C :=
  HolomorphicAxes.integrable a.axes (fun x => (a.axes x).harmonic_iff.mpr (a.harmonic x)) C h

def Splitting.endpoint : Endpoint K where
  base := L
  reduction := a.reduction
  realization := a.reduction.realization C (a.integrable C h)
  metric := a.source.h
  reg := a.source.reg
  power := a.source.power _

variable {M : ReductiveOfKahlerType K} [Nonempty M.Y.carrier] [CompactSpace M.Y.carrier]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (b : Splitting.{0,0} M)
    (C' : Cover (inducedJ (monodromyBundle M) b.H).endomorphism F)
    (h' : C'.Smooth)

theorem Splitting.endpoint_map (f : L ⟶ M) (t : L.Total) :
    (HiggsMorphisms.Hom.map ((Endpoint.functor K).map
      (show a.endpoint C h ⟶ b.endpoint C' h' from f)))
      (C.identify ((atlas K).identity L t)) =
      C'.identify ((atlas K).identity M (f.val.onTotal t)) :=
  Endpoint.onTotal (X := a.endpoint C h) (Y := b.endpoint C' h') f t

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
