import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyDevelopment
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionComparison

/-!
# Flat maps of the canonical monodromy bundles

A nonempty reference manifold gives the bundle of orbit classes on the
path cover. In the compact-fiber case the product charts over compact
neighborhoods give compactness of the total space. The equivariant-map
comparison and its projective specialization require no additional
choice of a smooth bundle or a horizontal distribution.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter Set
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u w v
local instance monodromyRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance monodromyRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]

namespace CoverAtlas
variable (D : CoverAtlas K B R S)

variable (L : ReductiveOfKahlerType K) [D.ContinuousDeck]

omit [D.ContinuousDeck] in
/-- Surjectivity forces the reference manifold to be nonempty.
This accounts for the nonemptiness hypothesis of the bundle constructor. -/
theorem project_surjective_iff (hs : Function.Surjective D.π) :
    Function.Surjective (D.project L) ↔ Nonempty L.Y.carrier := by
  constructor
  · intro h
    obtain ⟨x,_⟩ := h (D.base K.s₀.as)
    obtain ⟨_,y,_⟩ := D.onto L x
    exact ⟨y⟩
  · intro hn
    exact D.project_surjective L hs

/-- Compactness follows from a finite cover by product charts over
compact neighborhoods in the base. -/
theorem compact [CompactSpace S] [T2Space S] [CompactSpace L.Y.carrier]
    (hs : Function.Surjective D.π) : CompactSpace (D.Space L) := by
  have h : ∃ A : Set (D.Space L), IsCompact A ∧ D.project L ⁻¹' univ ⊆ A := by
    apply IsCompact.induction_on (p := fun U => ∃ A : Set (D.Space L),
      IsCompact A ∧ D.project L ⁻¹' U ⊆ A) isCompact_univ
    · exact ⟨∅,isCompact_empty,by simp⟩
    · rintro U W h ⟨A,hA,ha⟩
      exact ⟨A,hA,(preimage_mono h).trans ha⟩
    · rintro U W ⟨A,hA,ha⟩ ⟨C,hC,hc⟩
      exact ⟨A ∪ C,hA.union hC,union_subset_union ha hc⟩
    · intro s _
      obtain ⟨p,rfl⟩ := hs s
      obtain ⟨T,ht,hp,hT⟩ := exists_compact_subset (D.sheet_open p) (D.sheet_center p)
      let U : Set (S × L.Y.carrier) := T ×ˢ univ
      have hu : IsCompact U := ht.prod isCompact_univ
      have hu' : U ⊆ (D.chart L p).target := fun _ h => ⟨hT h.1,h.2⟩
      refine ⟨T,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp),
        (D.chart L p).symm '' U,hu.image_of_continuousOn ((D.chart L p).symm.continuousOn.mono hu'),?_⟩
      intro x hx
      exact ⟨D.chart L p x,⟨hx,mem_univ _⟩,(D.chart L p).left_inv (hT hx)⟩
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨hA.of_isClosed_subset isClosed_univ (by simpa using ha)⟩

end CoverAtlas


namespace PathCover

local instance monodromyReal (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable (L M : ReductiveOfKahlerType K)

instance spaceCompact [CompactSpace L.Y.carrier] : CompactSpace ((atlas K).Space L) := by
  have := K.compact
  exact (atlas K).compact L (surjective K)

variable [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]

/-- The smooth maps of the two constructed bundles preserving the
vertical complex structure and the two actual flat lifts. -/
abbrev FlatMaps :=
  {F : SmoothMorphism ((atlas K).bundle L (surjective K)) ((atlas K).bundle M (surjective K)) //
    F.FiberwiseHolomorphic ∧
      F.IsFlat ((atlas K).connection L (surjective K)) ((atlas K).connection M (surjective K))}

def flatEquiv : FlatMorphism L M ≃ FlatMaps L M :=
  (development K L).flatEquiv (development K M)

theorem flatEquiv_apply (f : FlatMorphism L M) (p : PathCover K) (y : L.Y.carrier) :
    (flatEquiv L M f).val.map ((atlas K).point L p y) = (atlas K).point M p (f.ψ y) :=
  (development K L).descend_apply (development K M) f p y

theorem flatEquiv_onTotal (f : FlatMorphism L M) (x : L.Total) :
    (flatEquiv L M f).val.map ((atlas K).identity L x) =
      (atlas K).identity M (f.onTotal x) := rfl

def admissibleEmbedding : Admissible.Hom L M ↪ FlatMaps L M :=
  (development K L).admissibleEmbedding (development K M)

open ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary

def projectiveEquiv (A : AlgebraicFiber L) (B' : AlgebraicFiber M)
    (a : ProjectiveFiber A) (b : ProjectiveFiber B') :
    Admissible.Hom L M ≃ FlatMaps L M :=
  (development K L).projectiveEquiv (development K M) A B' a b

theorem projective_eq_inclusion (A : AlgebraicFiber L) (B' : AlgebraicFiber M)
    (a : ProjectiveFiber A) (b : ProjectiveFiber B') (f : Admissible.Hom L M) :
    projectiveEquiv L M A B' a b f = admissibleEmbedding L M f := rfl

end PathCover
end NonlinearBKNMorphism.Graphs.Suspension

