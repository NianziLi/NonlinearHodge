import ComplexFiberBundle.Cohomology.Sheaves.FiberSheaf
import ComplexFiberBundle.Cohomology.Sheaves.TangentSheafExactness

/-! # Connecting classes for a vector-valued tangent sequence -/

noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace NonlinearHodge.PaperGeometry.FiberSheaf

universe u

variable {X : TopCat.{u}} {E B : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  {p : (x : X) → E x →ₗ[ℂ] B x}

/-- The three holomorphic section sheaves of the tangent sequence, before
applying any Hom functor. The kernel sheaf is obtained by restriction of
the same regularity predicate to the vertical tangent vectors. -/
structure Sequence (p : (x : X) → E x →ₗ[ℂ] B x) where
  total : TangentSheaves.RegularSections E
  base : TangentSheaves.RegularSections B
  regular_projection : ∀ {O : Opens X} (a : (x : O) → E x.val), total.pred a →
    base.pred (fun x => p x.val (a x))

namespace Sequence

variable (D : Sequence p)

def vertical : TangentSheaves.RegularSections (fun x => LinearMap.ker (p x)) :=
  D.total.comap (fun x => (LinearMap.ker (p x)).subtype.toAddMonoidHom)

def inclusion : D.vertical.sheaf ⟶ D.total.sheaf :=
  D.vertical.map D.total (fun x => (LinearMap.ker (p x)).subtype.toAddMonoidHom)
    (fun _ h => h)

def projection : D.total.sheaf ⟶ D.base.sheaf :=
  D.total.map D.base (fun x => (p x).toAddMonoidHom) D.regular_projection

def shortComplex : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk D.inclusion D.projection (by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext O
    apply AddCommGrpCat.ext
    intro a
    apply Subtype.ext
    funext x
    exact (a.val x).property)

theorem exact_on_sections (O : Opens X) (b : D.total.sections O) :
    D.shortComplex.g.hom.app (op O) b = 0 ↔
      ∃ a, D.shortComplex.f.hom.app (op O) a = b := by
  constructor
  · intro h
    have hb (x : O) : p x.val (b.val x) = 0 :=
      congrArg (fun a : D.base.sections O => a.val x) h
    exact ⟨⟨fun x => ⟨b.val x, hb x⟩, b.property⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    funext x
    exact (a.val x).property

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

theorem shortExact_of_local_lifts
    (lifts : ∀ (O : Opens X) (q : D.base.sections O) (x : O),
      ∃ (J : Opens X) (j : J ≤ O) (_ : x.val ∈ J) (m : D.total.sections J),
        ∀ y : J, p y.val (m.val y) = q.val ⟨y.val, j y.property⟩) :
    D.shortComplex.ShortExact := by
  apply TangentSheafExactness.shortExact_of_local_lifts
  · intro O s t ht
    apply Subtype.ext
    funext x
    exact Subtype.ext (congrArg (fun a : D.total.sections O => a.val x) ht)
  · exact fun O b => (D.exact_on_sections O b).mp
  · intro O q x hx
    obtain ⟨J, j, hxJ, m, hm⟩ := lifts O q ⟨x, hx⟩
    exact ⟨J, homOfLE j, ⟨m, Subtype.ext (funext hm)⟩, hxJ⟩

variable [HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X)]

/-- The connecting image in vector-valued H¹. For a tangent sequence
restricted to a fiber, and a constant base section, this is Kodaira–Spencer. -/
def connecting (hex : D.shortComplex.ShortExact) (q : D.base.sections ⊤) :
    Sheaf.H.{u+1} D.vertical.sheaf 1 :=
  SheafComparison.boundaryOfSection.{u,u,u+1} (X := X) (S := D.shortComplex) hex q

theorem connecting_eq_zero_of_lift (hex : D.shortComplex.ShortExact)
    (q : D.base.sections ⊤) (m : D.total.sections ⊤) (hm : ∀ x, p x.val (m.val x) = q.val x) :
    D.connecting hex q = 0 :=
  (SheafComparison.boundary_eq_zero_iff_lift_section.{u,u,u+1} hex q).mpr
    ⟨m, Subtype.ext (funext hm)⟩

end Sequence
end NonlinearHodge.PaperGeometry.FiberSheaf
