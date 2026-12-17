import ComplexFiberBundle.Geometry.PeriodMaps.FlatLineMonodromy
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


/- We use the covering by homology classes of chains from a basepoint.
The difference between two lifts of x is a cycle. Paths act by adding
their singular class, so transport is independent of subdivisions. -/
open ComplexFiberBundle.Geometry.PeriodMaps.CharacterQuotient

abbrev lifts (a : Anchors X) :=
  {q : X × PathQuotient X // endpointBoundary X q.2 =
    FreeAbelianGroup.of q.1 - FreeAbelianGroup.of a.base}

abbrev Deck (X : Type u) [TopologicalSpace X] := Multiplicative (IntegralH1 X)

namespace Anchors
variable (a : Anchors X)

def origin (x : X) : lifts a := ⟨(x,a.u x),a.ends x⟩
def proj (l : lifts a) : X := l.val.1

instance deckAction : MulAction (Deck X) (lifts a) where
  smul g u := ⟨(u.val.1,u.val.2 + g.toAdd.val), by
    rw [map_add, show endpointBoundary X g.toAdd.val = 0 from g.toAdd.property,
      add_zero,u.property]⟩
  one_smul u := by
    apply Subtype.ext
    exact Prod.ext rfl (add_zero _)
  mul_smul g h u := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change u.val.2 + (g.toAdd.val + h.toAdd.val) =
      (u.val.2 + h.toAdd.val) + g.toAdd.val
    abel

theorem inv_proj (g : Deck X) (u : lifts a) : a.proj (g • u) = a.proj u := rfl

theorem deck_transitive (u v : lifts a) (h : a.proj u = a.proj v) :
    ∃! g : Deck X, v = g • u := by
  change u.val.1 = v.val.1 at h
  let δ : IntegralH1 X := ⟨v.val.2 - u.val.2,by
    change endpointBoundary X (v.val.2 - u.val.2) = 0
    rw [map_sub,v.property,u.property,h,sub_self]⟩
  refine ⟨Multiplicative.ofAdd δ, ?_,?_⟩
  · exact Subtype.ext (Prod.ext h.symm
      (show v.val.2 = u.val.2 + (v.val.2 - u.val.2) by abel))
  · intro g hg
    have he : v.val.2 = u.val.2 + g.toAdd.val :=
      congrArg (fun q : lifts a => q.val.2) hg
    refine congrArg Multiplicative.ofAdd (show g.toAdd = δ from ?_)
    apply Subtype.ext
    change g.toAdd.val = v.val.2 - u.val.2
    rw [he]
    abel

def asMultiplicative (χ : Char X) : Deck X →* ℂˣ where
  toFun g := (χ g.toAdd).toMul
  map_one' := congrArg Additive.toMul (map_zero χ)
  map_mul' g h := congrArg Additive.toMul (map_add χ g.toAdd h.toAdd)

def follow (p : C(I,X)) : lifts a :=
  ⟨(p 1, a.u (p 0) + pathClass p),by
    rw [map_add,a.ends,endpointBoundary_pathClass]
    abel⟩

theorem follow_eq (p : C(I,X)) :
    a.follow p = Multiplicative.ofAdd (a.retract (pathClass p)) • a.origin (p 1) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change a.u (p 0) + pathClass p = a.u (p 1) + a.correct (pathClass p)
  rw [a.correct_path]
  abel

/-- In the descended line the scalar read in the two anchor frames is
exactly evaluation of the character on the closed-up chain. -/
theorem descended_line (χ : Char X) (p : C(I,X)) :
    Function.Bijective (iota (asMultiplicative χ) a.proj a.inv_proj
      (a.origin (p 1)) (show a.proj (a.origin (p 1)) = p 1 from rfl)) ∧
    ∀ z : ℂ, iota (asMultiplicative χ) a.proj a.inv_proj (a.follow p)
      (show a.proj (a.follow p) = p 1 from rfl) z =
      iota (asMultiplicative χ) a.proj a.inv_proj (a.origin (p 1)) rfl
        (((a.construct χ (pathClass p)).toMul : ℂ) * z) := by
  obtain ⟨hb,_,h⟩ := fiberCoordinates (asMultiplicative χ) a.proj a.inv_proj
    (fun x => ⟨a.origin x,rfl⟩) a.deck_transitive (p 1) (a.origin (p 1)) rfl
  refine ⟨hb,fun z => ?_⟩
  have he := h (Multiplicative.ofAdd (a.retract (pathClass p))) z
  apply Subtype.ext
  exact (congrArg (fun u : lifts a => q (asMultiplicative χ) (u,z)) (a.follow_eq p)).trans
    (congrArg Subtype.val he)

end Anchors

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
