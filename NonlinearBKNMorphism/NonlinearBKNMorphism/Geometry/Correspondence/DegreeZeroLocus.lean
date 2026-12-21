import NonlinearBKNMorphism.Geometry.Correspondence.FunctorImage
import NonlinearBKNMorphism.Geometry.Correspondence.ComponentMoment

/-!
# The degree-zero locus on the original suspensions

The test for vanishing is equality of maps on the path quotients.
In particular the zero locus is independent of choices of metrics,
Hamiltonians, sheets and local solutions of the gauge equation.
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
set_option maxHeartbeats 2400000
open ProjectiveMonodromy CategoryTheory

open ComplexFiberBundle.Geometry.HarmonicMetrics

namespace MatrixMetric.Matched

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    [Nonempty M.Y.carrier]
    {m : MatrixMetric L} {n : MatrixMetric M}
    {ωS : HiggsGerms.Form K.S} (X : Matched m ωS) (Y : Matched n ωS)
    (A : HiggsGerms.Sheets K)

/-- Forget the complex charts, retaining the actual map on path classes. -/
def raw (F : HiggsMorphisms.Hom (X.object A) (Y.object A)) : L.Total → M.Total :=
  (Y.identify A).symm ∘ F.map ∘ X.identify A

theorem raw_injective : Function.Injective (X.raw Y A) := by
  intro F G e
  apply HiggsMorphisms.Hom.ext
  intro z
  obtain ⟨t,rfl⟩ := (X.identify A).surjective z
  exact (Y.identify A).symm.injective (congrFun e t)

variable (h : (x : Domain L) →
      Hermitian _ ((inducedJ (monodromyBundle L) X.splitting.reduction.H).J x))
    (reg : SourcePower.Regular X.splitting.reduction.H h)
    (closed : Subfibrations.ClosedTwo (SourcePower.fundamental X.splitting.reduction.H h))
    [CompactSpace ((atlas K).Space L)]

include closed in
/-- The degree-zero condition on an individual holomorphic arrow is
equivalent to descent from a holomorphic equivariant map. -/
theorem degree_zero_iff (F : HiggsMorphisms.Hom (X.object A) (Y.object A)) :
    (X.realization A).DegreeZero (Y.realization A) h reg (X.smooth A) (Y.smooth A) F ↔
      ∃ f : FlatMorphism L M, X.raw Y A F = f.onTotal := by
  let e := (flatEquiv L M).trans (X.correspondence Y A h reg closed)
  have he (f : FlatMorphism L M) : X.raw Y A (e f).val = f.onTotal := by
    funext t
    exact (Y.identify A).symm_apply_eq.mpr (X.correspondence_total Y A h reg closed f t)
  constructor
  · intro hF
    obtain ⟨f,hf⟩ := e.surjective ⟨F,hF⟩
    exact ⟨f,by rw [← show (e f).val = F from congrArg Subtype.val hf,he]⟩
  · rintro ⟨f,hf⟩
    have h₀ : F = (e f).val := X.raw_injective Y A (hf.trans (he f).symm)
    rw [h₀]
    exact (e f).property

include closed in
theorem independent {m' : MatrixMetric L} {n' : MatrixMetric M}
    {ω' : HiggsGerms.Form K.S} (X' : Matched m' ω') (Y' : Matched n' ω')
    (A' : HiggsGerms.Sheets K)
    (h' : (x : Domain L) →
      Hermitian _ ((inducedJ (monodromyBundle L) X'.splitting.reduction.H).J x))
    (reg' : SourcePower.Regular X'.splitting.reduction.H h')
    (closed' : Subfibrations.ClosedTwo (SourcePower.fundamental X'.splitting.reduction.H h'))
    (F : HiggsMorphisms.Hom (X.object A) (Y.object A))
    (G : HiggsMorphisms.Hom (X'.object A') (Y'.object A'))
    (he : X.raw Y A F = X'.raw Y' A' G) :
    (X.realization A).DegreeZero (Y.realization A) h reg (X.smooth A) (Y.smooth A) F ↔
    (X'.realization A').DegreeZero (Y'.realization A') h' reg' (X'.smooth A') (Y'.smooth A') G := by
  rw [X.degree_zero_iff Y A h reg closed,X'.degree_zero_iff Y' A' h' reg' closed',he]

end MatrixMetric.Matched

namespace MatrixMetric

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]
    (m : MatrixMetric L) (n : MatrixMetric M)
    [CompactSpace ((atlas K).Space L)]

/-- Theorem 1.13 from the scalar Hamiltonian equations. The base supplies
a Kähler form, and the original monodromies determine the two harmonic
reductions. For every Kähler metric of the source the bijection covers the
identity on maps. In the projective case the admissible inclusion is onto. -/
theorem morphism_correspondence
    (hm : HamiltonianDirections L m.group m.form)
    (hn : HamiltonianDirections M n.group n.form) :
    ∃ (ωS : HiggsGerms.Form K.S) (A : HiggsGerms.Sheets K)
      (X : Matched m ωS) (Y : Matched n ωS),
      (∀ (h : (x : Domain L) →
          Hermitian _ ((inducedJ (monodromyBundle L) X.splitting.reduction.H).J x))
        (reg : SourcePower.Regular X.splitting.reduction.H h),
        Subfibrations.ClosedTwo (SourcePower.fundamental X.splitting.reduction.H h) →
        ∃ e : FlatMaps L M ≃ X.HolomorphicZero Y A h reg, ∀ (F : FlatMaps L M) (x : Domain L),
          (e F).val.map ((X.realization A).e x) = (Y.realization A).e (F.val.map x)) ∧
      Nonempty (FlatMaps L M ≃ X.HolomorphicZero Y A X.splitting.source.h
        X.splitting.source.reg) ∧
      (∀ (I J : Type) [Fintype I] [Fintype J] [CompactSpace M.Y.carrier],
        Coordinates L.Y I → Coordinates M.Y J → Function.Surjective (admissibleEmbedding L M)) := by
  let P := SimpsonFamily.harmonic K
  let X := m.matched (m.hasAction_of_component_directions hm) P.baseForm
  let Y := n.matched (n.hasAction_of_component_directions hn) P.baseForm
  refine ⟨P.baseForm,P.sheets,X,Y,?_,⟨X.canonical Y P.sheets⟩,?_⟩
  · intro h reg hc
    exact ⟨X.correspondence Y P.sheets h reg hc,X.correspondence_apply Y P.sheets h reg hc⟩
  intro I J _ _ _ a b
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact admissible_onto X.r.hasAction Y.r.hasAction a b

end MatrixMetric

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
