import NonlinearBKNMorphism.Cohomology.Sheaves.SheafComparison
import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentSequence
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Analysis.Complex.Basic

/-!
# Sheaves of homomorphisms in the relative tangent sequence

On every open set we use actual functions on the fibers. The input
regularity predicates can be expressed in holomorphic frames. A section
with values in the kernel of the projection is regular precisely when
its image in the middle bundle is regular.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace NonlinearHodge.PaperGeometry.TangentSheaves

universe u v

variable {X : TopCat.{u}}

/-- An additive local predicate on sections of a family over a topological space. -/
structure RegularSections (F : X → Type u) [∀ x, AddCommGroup (F x)]
    extends TopCat.LocalPredicate F where
  zero_mem : ∀ U : Opens X, pred (U := U) 0
  add_mem : ∀ {U : Opens X} {a b : (x : U) → F x}, pred a → pred b → pred (a + b)
  neg_mem : ∀ {U : Opens X} {a : (x : U) → F x}, pred a → pred (-a)

variable {F G : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, AddCommGroup (G x)]

namespace RegularSections

def sections (P : RegularSections F) (U : Opens X) : AddSubgroup ((x : U) → F x) where
  carrier := {a | P.pred a}
  zero_mem' := P.zero_mem U
  add_mem' := P.add_mem
  neg_mem' := P.neg_mem

def presheaf (P : RegularSections F) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (P.sections U.unop)
  map i := AddCommGrpCat.ofHom {
    toFun := fun a => ⟨fun x => a.val (i.unop x), P.res i.unop a.val a.property⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf (P : RegularSections F) : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨P.presheaf, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).2
    (TopCat.subpresheafToTypes.isSheaf P.toLocalPredicate)⟩

/-- Test regularity after applying a pointwise additive morphism. -/
def comap (Q : RegularSections G) (a : (x : X) → F x →+ G x) : RegularSections F where
  pred {U} s := Q.pred (U := U) (fun x => a x (s x))
  res i s h := Q.res i (fun x => a x (s x)) h
  locality s h := Q.locality (fun x => a x (s x)) h
  zero_mem U := by simpa only [Pi.zero_apply, map_zero] using! Q.zero_mem U
  add_mem := by
    intro U s t hs ht
    simpa only [Pi.add_apply, map_add] using! Q.add_mem hs ht
  neg_mem := by
    intro U s hs
    simpa only [Pi.neg_apply, map_neg] using! Q.neg_mem hs

/-- The sheaf map induced by postcomposition on regular sections. -/
def map (P : RegularSections F) (Q : RegularSections G) (a : (x : X) → F x →+ G x)
    (ha : ∀ {U : Opens X} (s : (x : U) → F x), P.pred s → Q.pred (fun x => a x (s x))) :
    P.sheaf ⟶ Q.sheaf where
  hom := {
    app := fun _ => AddCommGrpCat.ofHom {
      toFun := fun s => ⟨fun x => a x (s.val x), ha s.val s.property⟩
      map_zero' := Subtype.ext (funext (fun x => (a x).map_zero))
      map_add' := fun s t => Subtype.ext (funext (fun x => (a x).map_add _ _)) }
    naturality := by intros; rfl }

/-- Transporting a local regularity predicate through fiberwise equivalences
gives an isomorphic sheaf, by applying the equivalence to each section. -/
def comapIso (Q : RegularSections G) (e : (x : X) → F x ≃+ G x) :
    (Q.comap (fun x => (e x).toAddMonoidHom)).sheaf ≅ Q.sheaf where
  hom := (Q.comap (fun x => (e x).toAddMonoidHom)).map Q
    (fun x => (e x).toAddMonoidHom) (fun _ hs => hs)
  inv := Q.map _ (fun x => (e x).symm.toAddMonoidHom) (by
    intro U s hs
    change Q.pred (fun x => e x ((e x).symm (s x)))
    simpa only [AddEquiv.apply_symm_apply] using hs)
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro a
    exact Subtype.ext (funext (fun x => (e x).symm_apply_apply (a.val x)))
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro a
    exact Subtype.ext (funext (fun x => (e x).apply_symm_apply (a.val x)))

end RegularSections

variable {E B : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]

/-- Coefficient fibers, identified with the tensor product of the base cotangent
space and the vertical tangent space under finite dimensionality. -/
abbrev Coeff (p : (x : X) → E x →ₗ[ℂ] B x) (x : X) := B x →ₗ[ℂ] LinearMap.ker (p x)

abbrev Middle (E B : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] (x : X) := B x →ₗ[ℂ] E x

def inclusionAt (p : (x : X) → E x →ₗ[ℂ] B x) (x : X) : Coeff p x →+ Middle E B x where
  toFun a := (LinearMap.ker (p x)).subtype.comp a
  map_zero' := rfl
  map_add' _ _ := rfl

def projectionAt (p : (x : X) → E x →ₗ[ℂ] B x) (x : X) :
    Middle E B x →+ (B x →ₗ[ℂ] B x) where
  toFun a := (p x).comp a
  map_zero' := LinearMap.ext (fun _ => (p x).map_zero)
  map_add' _ _ := LinearMap.ext (fun _ => (p x).map_add _ _)

/-- Local analytic inputs for the Hom sequence of a holomorphic bundle map.
For the tangent sequence take p = df. -/
structure HolomorphicSequence (p : (x : X) → E x →ₗ[ℂ] B x) where
  ambient : RegularSections (Middle E B)
  base : RegularSections (Middle B B)
  projection_regular : ∀ {U : Opens X} (s : (x : U) → Middle E B x), ambient.pred s →
    base.pred (fun x => projectionAt p x (s x))
  identity_regular : base.pred (U := ⊤) (fun _ => LinearMap.id)

namespace HolomorphicSequence

variable {p : (x : X) → E x →ₗ[ℂ] B x} (D : HolomorphicSequence p)

def coefficient : RegularSections (Coeff p) := D.ambient.comap (inclusionAt p)

def inclusion : D.coefficient.sheaf ⟶ D.ambient.sheaf :=
  D.coefficient.map D.ambient (inclusionAt p) (fun _ hs => hs)

def projection : D.ambient.sheaf ⟶ D.base.sheaf :=
  D.ambient.map D.base (projectionAt p) D.projection_regular

theorem inclusion_projection : D.inclusion ≫ D.projection = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro a
  apply Subtype.ext
  funext x
  exact LinearMap.ext (fun t => (a.val x t).property)

def shortComplex : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk D.inclusion D.projection D.inclusion_projection

theorem inclusion_injective (U : Opens X) :
    Function.Injective (D.inclusion.hom.app (op U)) := by
  intro a b h
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  exact congrArg (fun s : D.ambient.sections U => s.val x t) h

/-- A regular section whose projection vanishes has a unique vertical-valued
factorization. Its regularity follows from that of its image in the middle bundle. -/
theorem exact_on_sections (U : Opens X) (b : D.ambient.sections U)
    (h : D.projection.hom.app (op U) b = 0) :
    ∃ a : D.coefficient.sections U, D.inclusion.hom.app (op U) a = b := by
  have hzero (x : U) (v : B x) : p x (b.val x v) = 0 :=
    congrArg (fun s : D.base.sections U => s.val x v) h
  let a (x : U) : Coeff p x :=
    (b.val x).codRestrict _ (fun v => hzero x v)
  refine ⟨⟨a, ?_⟩, ?_⟩
  · change D.ambient.pred (fun x => (inclusionAt p x) (a x))
    exact b.property
  · rfl

/-- The actual identity section whose connecting image defines the extension class. -/
def identity : D.shortComplex.X₃.obj.obj (op (⊤ : Opens X)) :=
  ⟨fun _ => LinearMap.id, D.identity_regular⟩

/-- Existence of one globally regular family of actual right inverses. -/
def HasGlobalSplitting : Prop :=
  ∃ σ : (x : X) → Splittings.Splitting (p x),
    D.ambient.pred (U := ⊤) (fun x => (σ x).val)

theorem identity_lifts_iff :
    (∃ t : D.ambient.sections (⊤ : Opens X),
      D.projection.hom.app (op ⊤) t = D.identity) ↔ D.HasGlobalSplitting := by
  constructor
  · rintro ⟨t, ht⟩
    let σ (x : X) : Splittings.Splitting (p x) :=
      ⟨t.val ⟨x, by simp⟩, fun v =>
        congrArg (fun s : D.base.sections (⊤ : Opens X) => s.val ⟨x, by simp⟩ v) ht⟩
    exact ⟨σ, t.property⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨fun x => (σ x).val, hσ⟩, Subtype.ext ?_⟩
    funext x
    exact LinearMap.ext (σ x).property

/-- The Yoneda connecting image of the identity vanishes precisely when the
tangent projection has a globally regular splitting. No Čech or Dolbeault
comparison is needed for this obstruction criterion. -/
theorem extensionClass_zero_iff_globalSplitting
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [CategoryTheory.HasExt.{v} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (hS : D.shortComplex.ShortExact) :
    SheafComparison.boundaryOfSection hS D.identity = 0 ↔ D.HasGlobalSplitting :=
  (SheafComparison.boundary_eq_zero_iff_lift_section hS D.identity).trans D.identity_lifts_iff

section Tensor

open scoped TensorProduct

variable [∀ x, FiniteDimensional ℂ (B x)]

/-- Regular sections of the fiberwise tensor product of the pulled-back
cotangent and vertical tangent. In finite dimension regularity can be
tested after canonical contraction. This is a model by sections. -/
def tensorCoefficient : RegularSections (X := X)
    (fun x => Module.Dual ℂ (B x) ⊗[ℂ] LinearMap.ker (p x)) :=
  D.coefficient.comap (fun x =>
    (dualTensorHomEquiv ℂ (B x) (LinearMap.ker (p x))).toAddEquiv.toAddMonoidHom)

/-- Canonical identification of the tensor-valued coefficient sheaf and the
Hom-valued coefficient sheaf. On pure tensors the forward map is contraction. -/
def tensorCoefficientIso : D.tensorCoefficient.sheaf ≅ D.coefficient.sheaf :=
  D.coefficient.comapIso (fun x =>
    (dualTensorHomEquiv ℂ (B x) (LinearMap.ker (p x))).toAddEquiv)

/-- The induced additive equivalence on first sheaf cohomology. This is
functoriality of Ext out of the constant integer sheaf in its second argument. -/
def toTensorH1
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [CategoryTheory.HasExt.{v} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] :
    Sheaf.H.{v} D.coefficient.sheaf 1 ≃+ Sheaf.H.{v} D.tensorCoefficient.sheaf 1 :=
  ((CategoryTheory.Abelian.extFunctorObj (SheafComparison.IntegerSheaf.{u,u} X) 1).mapIso
    D.tensorCoefficientIso.symm).addCommGroupIsoToAddEquiv

end Tensor

end HolomorphicSequence

open scoped Manifold

/-- The sheaf-theoretic input for the *actual* complex differential df.
The coefficient fiber is definitionally `TangentSequence.Coefficient f x`. -/
abbrev DifferentialSequence {M N V W : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [TopologicalSpace M] [ChartedSpace V M] [TopologicalSpace N] [ChartedSpace W N]
    (f : M → N) :=
  HolomorphicSequence (X := TopCat.of M)
    (E := fun x => TangentSpace 𝓘(ℂ, V) x)
    (B := fun x => TangentSpace 𝓘(ℂ, W) (f x))
    (TangentSequence.projection (E := V) (B := W) f)

end NonlinearHodge.PaperGeometry.TangentSheaves
