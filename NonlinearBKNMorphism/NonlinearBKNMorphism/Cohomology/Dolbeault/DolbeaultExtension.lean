import NonlinearBKNMorphism.Cohomology.Sheaves.TangentSheaves
import NonlinearBKNMorphism.Cohomology.Sheaves.SheafComparison
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.ExtNaturality
import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The comparison via the short Dolbeault resolution

The tangent Hom sequence maps to the short sequence of holomorphic sections,
smooth sections and closed (0,1)-forms. Subtracting the horizontal component
gives a vertical correction. The map on the quotient is minus curvature
because the paper uses the positive local correction ∇ − σ.
-/

noncomputable section
open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
namespace NonlinearHodge.PaperGeometry.DolbeaultExtension
open TangentSheaves

universe u e
variable {X : TopCat.{u}} {E B W : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
variable {p : (x : X) → E x →ₗ[ℂ] B x}

abbrev Form (p : (x : X) → E x →ₗ[ℂ] B x) (W : X → Type u)
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] (x : X) :=
  W x →ₛₗ[starRingEnd ℂ] Coeff p x

/-- The vertical component of an ambient homomorphism, relative to a right inverse. -/
def verticalPart (s : ∀ x, B x →ₗ[ℂ] E x)
    (right : ∀ x b, p x (s x b) = b) (x : X) : Middle E B x →+ Coeff p x where
  toFun L := (L - (s x).comp ((p x).comp L)).codRestrict _ (by
    intro b
    change p x (L b - s x (p x (L b))) = 0
    rw [map_sub, right, sub_self])
  map_zero' := by ext; simp
  map_add' a b := by
    ext t
    change a t + b t - s x (p x (a t + b t)) =
      (a t - s x (p x (a t))) + (b t - s x (p x (b t)))
    rw [map_add, map_add]
    abel

/-- Restricted to the vertical subbundle the comparison is the identity. -/
theorem verticalPart_inclusion (s : ∀ x, B x →ₗ[ℂ] E x)
    (right : ∀ x b, p x (s x b) = b) (x : X) (a : Coeff p x) :
    verticalPart s right x (inclusionAt p x a) = a := by
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  change (a b : E x) - s x (p x (a b)) = (a b : E x)
  rw [(a b).property, map_zero, sub_zero]

/-- Multiplication of the curvature by a base endomorphism, with the sign
forced by differentiating L − ∇q. The form is conjugate-linear on the complex tangent W. -/
def signedCurvature (r : (x : X) → Form p W x) (x : X) :
    Middle B B x →+ Form p W x where
  toFun q := -((LinearMap.lcomp ℂ _ q).comp (r x))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_comm]

@[simp] theorem signedCurvature_id (r : (x : X) → Form p W x) (x : X) :
    signedCurvature r x LinearMap.id = -(r x) := by ext; rfl

/-- Degree zero and the sheaf of closed degree-one forms in a Dolbeault
resolution. Its short exactness invokes local exactness and the characterization
of the kernel of the Dolbeault operator. -/
structure Resolution (D : HolomorphicSequence p) (W : X → Type u)
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] where
  smooth : RegularSections (Coeff p)
  closed : RegularSections (Form p W)
  holSmooth : ∀ {U : Opens X} (a : (x : U) → Coeff p x), D.coefficient.pred a → smooth.pred a
  dbar : smooth.sheaf ⟶ closed.sheaf
  dbar_hol : (D.coefficient.map smooth (fun _ => AddMonoidHom.id _) holSmooth) ≫ dbar = 0

variable {D : HolomorphicSequence p}

def Resolution.shortComplex (A : Resolution D W) :=
  ShortComplex.mk (D.coefficient.map A.smooth (fun _ => AddMonoidHom.id _) A.holSmooth)
    A.dbar A.dbar_hol

/-- Coordinate form of the analytic square. In a holomorphic frame `h`
is the vertical coordinate of a holomorphic lift and `a` is right
composition with its holomorphic projection. `n` is the smooth connection
coefficient. The negative sign follows from the Fréchet derivative. -/
theorem coordinate_vertical_derivative {T V F : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {n : T → V} {a : T → V →L[ℂ] F} {h : T → F} {x : T}
    (hn : DifferentiableAt ℝ n x) (ha : DifferentiableAt ℂ a x)
    (hh : DifferentiableAt ℂ h x) (v : T) :
    LocalDolbeault.dbar (fun y => h y - a y (n y)) x v =
      -(a x (LocalDolbeault.dbar n x v)) := by
  have eval : DifferentiableAt ℂ (fun q : (V →L[ℂ] F) × V => q.1 q.2) (a x, n x) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := F)).hasFDerivAt (a x, n x)).differentiableAt
  have hprod : DifferentiableAt ℝ (fun y => a y (n y)) x :=
    DifferentiableAt.comp (g := fun q : (V →L[ℂ] F) × V => q.1 q.2)
      (f := fun y => (a y, n y)) x (eval.restrictScalars ℝ) ((ha.restrictScalars ℝ).prodMk hn)
  have hfun : (fun y => h y - a y (n y)) = fun y => -(a y (n y) - h y) :=
    funext (fun y => (neg_sub _ _).symm)
  rw [hfun]
  change LocalDolbeault.antiPart (fderiv ℝ (fun y => -(a y (n y) - h y)) x) v = _
  rw [fderiv_fun_neg]
  have negApply (L : T →L[ℝ] F) : LocalDolbeault.antiPart (-L) v = -LocalDolbeault.antiPart L v := by
    simp only [LocalDolbeault.antiPart_apply, neg_apply, smul_neg, ← neg_add]
  rw [negApply]
  change -(LocalDolbeault.dbar (fun y => a y (n y) - h y) x v) = _
  rw [LocalDolbeault.dbar_sub_holomorphic hprod hh, LocalDolbeault.dbar_frame ha hn]

/-- Analytic conditions on sections on arbitrary opens. In a holomorphic
frame the last field is the Leibniz rule with holomorphic L and q=df∘L,
when the local ∂̄ of the coefficients of ∇ is r. -/
structure LocalRules (A : Resolution D W) (s : ∀ x, B x →ₗ[ℂ] E x)
    (right : ∀ x b, p x (s x b) = b) (r : (x : X) → Form p W x) : Prop where
  middleRegular : ∀ {U : Opens X} (a : (x : U) → Middle E B x), D.ambient.pred a →
    A.smooth.pred (fun x => verticalPart s right x (a x))
  rightRegular : ∀ {U : Opens X} (a : (x : U) → Middle B B x), D.base.pred a →
    A.closed.pred (fun x => signedCurvature r x (a x))
  localDerivative : ∀ {U : Opens X} (a : D.ambient.sections U) (x : U),
    ((A.dbar.hom.app (op U)) ⟨fun t => verticalPart s right t (a.val t),
      middleRegular a.val a.property⟩).val x = signedCurvature r x (projectionAt p x (a.val x))

/-- The actual morphism of short complexes, constructed from the connection. -/
def comparison (A : Resolution D W) (s : ∀ x, B x →ₗ[ℂ] E x)
    (right : ∀ x b, p x (s x b) = b) (r : (x : X) → Form p W x)
    (L : LocalRules A s right r) : D.shortComplex ⟶ A.shortComplex where
  τ₁ := 𝟙 _
  τ₂ := D.ambient.map A.smooth (verticalPart s right) L.middleRegular
  τ₃ := D.base.map A.closed (signedCurvature r) L.rightRegular
  comm₁₂ := by
    ext U a
    apply Subtype.ext
    funext x
    exact (verticalPart_inclusion s right x (a.val x)).symm
  comm₂₃ := by
    ext U a
    apply Subtype.ext
    funext x
    exact L.localDerivative a x

open SheafComparison
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasExt.{e} (AbSheaf.{u,u} X)]

/-- Direct sheaf-cohomology version. The sign is the one belonging to the
connecting map of the short analytic resolution. On an adapted cover, a
primitive of −R is σᵢ − ∇. Its Čech difference is σⱼ − σᵢ, as in §3.1. -/
theorem eq_of_extension_diagram (A : Resolution D W) (hD : D.shortComplex.ShortExact)
    (hA : A.shortComplex.ShortExact) (s : ∀ x, B x →ₗ[ℂ] E x)
    (right : ∀ x b, p x (s x b) = b) (r : Sections A.shortComplex.X₃)
    (L : LocalRules A s right (fun x => r.val ⟨x, Set.mem_univ x⟩)) :
    boundaryOfSection.{u,u,e} hD D.identity = boundaryOfSection hA (-r) := by
  let φ := comparison A s right (fun x => r.val ⟨x, Set.mem_univ x⟩) L
  have natural := ExtNaturality.extClass_naturality hD hA φ
  change hD.extClass.comp (Ext.mk₀ (𝟙 D.shortComplex.X₁)) (add_zero 1) =
      (Ext.mk₀ φ.τ₃).comp hA.extClass (zero_add 1) at natural
  rw [Ext.comp_mk₀_id] at natural
  let t := (sectionEquiv D.shortComplex.X₃).symm D.identity
  have signed : φ.τ₃.hom.app (op ⊤) D.identity = -r := by
    apply Subtype.ext
    funext x
    exact signedCurvature_id _ _
  have ht : t ≫ φ.τ₃ = (sectionEquiv A.shortComplex.X₃).symm (-r) := by
    apply (sectionEquiv A.shortComplex.X₃).injective
    rw [sectionEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply, signed]
  change (Ext.mk₀ t).comp hD.extClass _ = _
  erw [natural, Ext.mk₀_comp_mk₀_assoc, ht]
  rfl

end NonlinearHodge.PaperGeometry.DolbeaultExtension
