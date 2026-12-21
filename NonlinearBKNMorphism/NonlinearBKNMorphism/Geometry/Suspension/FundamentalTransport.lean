import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Equivalence

/-! # Monodromy over a path-connected base

The categorical part of Theorem 3.19 uses the actual fundamental group and
fundamental groupoid. It applies to any category of fibers. A geometric
application supplies the functor of parallel transport, holomorphic local
triviality, and suspension.
-/

noncomputable section

open CategoryTheory

namespace NonlinearHodge.PaperGeometry.FundamentalTransport

universe u

variable {S : Type u} [TopologicalSpace S] (s : S)

/-- Inclusion of the basepoint and all its automorphisms. Multiplication
and composition use mathlib's fundamental group convention. -/
def basedInclusion : SingleObj (FundamentalGroup S s) ⥤ FundamentalGroupoid S :=
  SingleObj.functor (MonoidHom.id (End (FundamentalGroupoid.mk s)))

instance : (basedInclusion s).Full where
  map_surjective p := ⟨End.of p, rfl⟩

instance : (basedInclusion s).Faithful where
  map_injective h := End.ext h

instance [PathConnectedSpace S] : (basedInclusion s).EssSurj where
  mem_essImage y := by
    let p : Path s y.as := PathConnectedSpace.somePath s y.as
    exact ⟨SingleObj.star _, ⟨(Groupoid.isoEquivHom (FundamentalGroupoid.mk s) y).symm ⟦p⟧⟩⟩

instance [PathConnectedSpace S] : (basedInclusion s).IsEquivalence where

/-- Restrict transport to the based fiber, producing an action of the
fundamental group in the fiber category. -/
def monodromy {D : Type (u + 1)} [LargeCategory D] [PathConnectedSpace S] :
    (FundamentalGroupoid S ⥤ D) ≌ Action D (FundamentalGroup S s) :=
  (Equivalence.congrLeft (E := D) (basedInclusion s).asEquivalence).symm.trans
    (Action.functorCategoryEquivalence D (FundamentalGroup S s)).symm

end NonlinearHodge.PaperGeometry.FundamentalTransport
