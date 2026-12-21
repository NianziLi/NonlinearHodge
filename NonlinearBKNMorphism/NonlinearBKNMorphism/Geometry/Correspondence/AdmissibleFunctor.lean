import NonlinearBKNMorphism.Geometry.Correspondence.Admissible
import NonlinearBKNMorphism.Geometry.HarmonicMetric.SimpsonChartMorphism

/-!
# Admissible maps of realized Simpson operators

The source arrows are those of Li–Sheng, Definition 5.20. The input at
a pair of objects is an infinitesimal condition on the two operators.
It does not mention an arrow. Differentiating equivariance for the joint
monodromy closure gives the two compatibility equations, and hence the
faithful functor of Proposition 5.22 for such a family of realizations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Admissible

open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonRealization
open scoped Manifold

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

variable {K : KahlerBase.{0}} {X Y : ReductiveOfKahlerType K} {ι : Type}

/-- A tangent vector determined by an actual derivative on the fiber. -/
def Velocity (X : ReductiveOfKahlerType K) (c : ℂ → X.Y.carrier) (y : X.Y.carrier)
    (v : X.Y.model) : Prop :=
  c 0 = y ∧ MDifferentiableAt 𝓘(ℂ,ℂ) J(X.Y) c 0 ∧
    mfderiv 𝓘(ℂ,ℂ) J(X.Y) c 0 (1 : ℂ) = v

abbrev Fields (X : ReductiveOfKahlerType K) := X.Y.carrier → X.Y.model

/-- The two orbit fields come from the same curve through the identity
of the joint monodromy closure. Only its action has to be differentiated. -/
def generators (X Y : ReductiveOfKahlerType K) : Set (Fields X × Fields Y) :=
  {a | ∃ c : ℂ → jointMonodromyClosure X Y, c 0 = 1 ∧
    (∀ y, Velocity X (fun t => X.act (proj₁ X Y (c t)) y) y (a.1 y)) ∧
    (∀ z, Velocity Y (fun t => Y.act (proj₂ X Y (c t)) z) z (a.2 z))}

def JointSpan (Γ : Coeff X ι) (Γ' : Coeff Y ι) : Prop :=
  ∀ i v, (Γ i v, Γ' i v) ∈ Submodule.span ℂ (generators X Y)

theorem velocity_natural (f : FlatMorphism X Y) {c : ℂ → X.Y.carrier} {d : ℂ → Y.Y.carrier}
    {y : X.Y.carrier} {a : X.Y.model} {b : Y.Y.model}
    (hc : Velocity X c y a) (hd : Velocity Y d (f.ψ y) b) (e : f.ψ ∘ c = d) :
    mfderiv J(X.Y) J(Y.Y) f.ψ y a = b := by
  obtain ⟨rfl,hc,rfl⟩ := hc
  subst d
  have h := mfderiv_comp (0 : ℂ) (f.ψ.holomorphic (c 0)) hc
  exact (DFunLike.congr_fun h.symm (1 : ℂ)).trans hd.2.2

def naturalFields (f : FlatMorphism X Y) : Submodule ℂ (Fields X × Fields Y) where
  carrier := {a | ∀ y, mfderiv J(X.Y) J(Y.Y) f.ψ y (a.1 y) = a.2 (f.ψ y)}
  zero_mem' := fun y => map_zero _
  add_mem' := by
    intro a b ha hb y
    exact (map_add (mfderiv J(X.Y) J(Y.Y) f.ψ y) _ _).trans (congrArg₂ (· + ·) (ha y) (hb y))
  smul_mem' := by
    intro t a ha y
    exact (map_smul (mfderiv J(X.Y) J(Y.Y) f.ψ y) t _).trans (congrArg (t • ·) (ha y))

theorem joint_natural (f : Hom X Y) :
    Submodule.span ℂ (generators X Y) ≤ naturalFields f.val := by
  apply Submodule.span_le.mpr
  rintro a ⟨c,_,hc,hd⟩ y
  exact velocity_natural f.val (hc y) (hd (f.val.ψ y))
    (funext fun t => joint_equivariant f.property (c t) y)

theorem JointSpan.intertwines {Γ : Coeff X ι} {Γ' : Coeff Y ι}
    (h : JointSpan Γ Γ') (f : Hom X Y) : Intertwines f.val Γ Γ' :=
  fun i v y => joint_natural f (h i v) y

/-- A collection of realized operators subject to a pairwise condition
on the infinitesimal actions. No total maps are part of this input. -/
structure Family (K : KahlerBase.{0}) (ι : Type) where
  sheets : Sheets K ι
  Γ : ∀ X : ReductiveOfKahlerType K, Coeff X ι
  Φ : ∀ X : ReductiveOfKahlerType K, Coeff X ι
  model : ∀ X, Realization sheets X (Γ X) (Φ X)
  gamma : ∀ X Y, JointSpan (Γ X) (Γ Y)
  phi : ∀ X Y, JointSpan (Φ X) (Φ Y)

namespace Family
variable (R : Family K ι)

def lift (f : Hom X Y) : HiggsMorphisms.Hom (R.model X).obj (R.model Y).obj := by
  have h := totalMap_higgs_at (R.model X) (R.model Y) f.val
    ((R.gamma X Y).intertwines f) ((R.phi X Y).intertwines f)
  exact ⟨⟨_,fun x => (h x).1⟩,totalMap_over _ _ f.val,fun x => (h x).2⟩

theorem lift_total (f : Hom X Y) (t : X.Total) :
    (R.lift f).map ((R.model X).e t) = (R.model Y).e (f.val.onTotal t) := by
  change totalMap _ _ f.val _ = _
  simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply]

def functor : ReductiveOfKahlerType K ⥤ HiggsMorphisms.Object K.S where
  obj X := (R.model X).obj
  map f := R.lift f
  map_id X := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := (R.model X).e.surjective x
    rw [lift_total]
    exact Quot.inductionOn t fun _ => rfl
  map_comp {X Y Z} f g := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := (R.model X).e.surjective x
    change (R.lift (f ≫ g)).map _ = (R.lift g).map ((R.lift f).map _)
    rw [lift_total,lift_total,lift_total]
    exact Quot.inductionOn t fun _ => rfl

instance faithful : R.functor.Faithful where
  map_injective {X Y f g} h := by
    apply Subtype.ext
    apply AdmissibleCategory.onTotal_injective X Y
    funext t
    have he := congrArg (fun a : HiggsMorphisms.Hom (R.model X).obj (R.model Y).obj =>
      a.map ((R.model X).e t)) h
    exact (R.model Y).e.injective ((R.lift_total f t).symm.trans (he.trans (R.lift_total g t)))

theorem onTotal (f : X ⟶ Y) (t : X.Total) :
    (HiggsMorphisms.Hom.map (R.functor.map f)) ((R.model X).e t) =
      (R.model Y).e (f.val.onTotal t) := R.lift_total f t

/-- The arrows of the category agree with the admissible embedding
of Theorem 1.13 on all representatives of the path quotient. -/
theorem onFiber (f : Hom X Y) (p : K.Cover) (y : X.Y.carrier) :
    (HiggsMorphisms.Hom.map (R.functor.map f)) ((R.model X).e (X.bracket p y)) =
      (R.model Y).e (Y.bracket p ((inclusion f).ψ y)) :=
  R.onTotal f (X.bracket p y)

/-- Under the algebraicity hypotheses of Proposition 5.23, the same
functorial action applies to every flat map of the two objects. -/
theorem projective (A : AlgebraicFiber X) (B : AlgebraicFiber Y)
    (hp : ProjectiveFiber A) (hq : ProjectiveFiber B)
    (f : FlatMorphism X Y) (t : X.Total) :
    (HiggsMorphisms.Hom.map (R.functor.map ((projectiveEquiv A B hp hq).symm f)))
      ((R.model X).e t) = (R.model Y).e (f.onTotal t) :=
  R.onTotal _ t

end Family
end NonlinearBKNMorphism.Admissible
