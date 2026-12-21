import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionCriterion
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissibleSuspensions
import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsMorphisms

/-!
# Faithful functor on compact harmonic path suspensions

This is the compact case of Theorem 1.4 with a choice of harmonic reduction
and holomorphic realization for each object. The comparison of arrows is
deduced from the degree-zero theorem, with no joint velocity hypothesis.
The image on arrows has the original underlying map of path quotients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics
open Hamiltonian Bochner SmoothMorphism Coupling.Global
open scoped Manifold ContDiff

local instance functorReal (Y : ComplexManifold.{0}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance functorTower (Y : ComplexManifold.{0}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance functorManifold (Y : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _
local instance functorConnected (K : KahlerBase.{0}) : ConnectedSpace K.S.carrier :=
  K.connected

attribute [local instance] chartsModule chartsTower
set_option maxHeartbeats 1200000

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "R(" M ")" => 𝓘(ℝ,ComplexManifold.model M)

theorem d_complex {M N : ComplexManifold.{0}} {f : M.carrier → N.carrier} (x : M.carrier)
    (hr : MDifferentiableAt R(M) R(N) f x) (hc : MDifferentiableAt J(M) J(N) f x)
    (v : M.model) :
    (mfderiv J(M) J(N) f x v : N.model) = D M.model N.model f x v := by
  let p := chartAt M.model x x
  let g := chartAt N.model (f x) ∘ f ∘ (chartAt M.model x).symm
  have h : DifferentiableWithinAt ℂ g (Set.range (id : M.model → M.model)) p :=
    hc.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ] at h
  unfold D mfderiv
  rw [ite_eq_left hr,ite_eq_left hc]
  change fderivWithin ℂ g (Set.range (id : M.model → M.model)) p v =
    fderivWithin ℝ g (Set.range (id : M.model → M.model)) p v
  rw [Set.range_id,fderivWithin_univ,fderivWithin_univ,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

variable {K : KahlerBase.{0}}

abbrev TangentModel (L : ReductiveOfKahlerType K) := K.S.model × L.Y.model
abbrev Domain (L : ReductiveOfKahlerType K) := (atlas K).Space L

/-- The two objectwise identifications are on the total complex structure
and the real representative of the Higgs tensor. -/
structure Realization {L : ReductiveOfKahlerType K} [Nonempty L.Y.carrier]
    (c : Reduction.{0,0} L) where
  obj : HiggsMorphisms.Object K.S
  e : Domain L ≃ obj.total.carrier
  projects : ∀ x, obj.projection (e x) = (monodromyBundle L).f x
  regular : MDifferentiable 𝓘(ℝ,TangentModel L) R(obj.total) e
  inverse : MDifferentiable R(obj.total) 𝓘(ℝ,TangentModel L) e.symm
  complex : ∀ x (v : TangentModel L), D (TangentModel L) obj.total.model e x
      ((inducedJ (monodromyBundle L) c.H).J x v) =
    Complex.I • D (TangentModel L) obj.total.model e x v
  field : ∀ x (v : K.S.model), D (TangentModel L) obj.total.model e x
      (((realHiggs (monodromyBundle L) c.θ).theta x v).val) = obj.theta (e x) v

/-- The compact source and the metric used to measure the degree
are properties of each endpoint, independent of the arrows. -/
structure Endpoint (K : KahlerBase.{0}) where
  base : ReductiveOfKahlerType K
  [nonempty : Nonempty base.Y.carrier]
  [compact : CompactSpace base.Y.carrier]
  reduction : Reduction.{0,0} base
  realization : Realization reduction
  metric : (x : Domain base) → Hermitian _ ((inducedJ (monodromyBundle base) reduction.H).J x)
  reg : SourcePower.Regular reduction.H metric
  power : ClosedPowerOn (SourcePower.fundamental reduction.H metric) (sourceDim K.S.model base.Y.model - 1)

attribute [instance] Endpoint.nonempty Endpoint.compact

namespace Endpoint
instance : Category.{0} (Endpoint K) where
  Hom X Y := X.base ⟶ Y.base
  id X := 𝟙 X.base
  comp f g := f ≫ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X Y : Endpoint K} (f : X ⟶ Y)

def geometric : X.reduction.HiggsMaps Y.reduction X.metric X.reg :=
  X.reduction.admissible Y.reduction X.metric X.reg X.power f

theorem geometric_total (t : X.base.Total) :
    (geometric f).val.map ((atlas K).identity X.base t) =
      (atlas K).identity Y.base (f.val.onTotal t) := rfl

theorem geometric_higgs :
    (geometric f).val.IsHiggs
      (inducedJ (monodromyBundle X.base) X.reduction.H)
      (inducedJ (monodromyBundle Y.base) Y.reduction.H)
      (realHiggs (monodromyBundle X.base) X.reduction.θ)
      (realHiggs (monodromyBundle Y.base) Y.reduction.θ) :=
  (geometric f).property.choose

abbrev realizationTarget (X : Endpoint K) := X.realization.obj.total
local notation "M(" X ")" => (realizationTarget X)
local notation "V(" X ")" => (TangentModel (Endpoint.base X))

def transport : M(X).carrier → M(Y).carrier :=
  Y.realization.e ∘ (geometric f).val.map ∘ X.realization.e.symm

theorem transport_apply (x : Domain X.base) :
    transport f (X.realization.e x) = Y.realization.e ((geometric f).val.map x) := by
  simp [transport]

theorem transport_regular : MDifferentiable R(M(X)) R(M(Y)) (transport f) :=
  Y.realization.regular.comp
    (((geometric f).val.smooth.mdifferentiable (by simp)).comp X.realization.inverse)

def derivative (X : Endpoint K) (x : Domain X.base) : V(X) →L[ℝ] M(X).model :=
  D V(X) M(X).model X.realization.e x

theorem derivative_onto (X : Endpoint K) (x : Domain X.base) :
    Function.Surjective (X.derivative x) := by
  have hd := mfderiv_comp (X.realization.e x) (X.realization.regular
    (X.realization.e.symm (X.realization.e x))) (X.realization.inverse (X.realization.e x))
  change (D M(X).model M(X).model (X.realization.e ∘ X.realization.e.symm) (X.realization.e x)) =
    (X.derivative (X.realization.e.symm (X.realization.e x))).comp
      (D M(X).model V(X) X.realization.e.symm (X.realization.e x)) at hd
  rw [Equiv.self_comp_symm,Equiv.symm_apply_apply] at hd
  unfold D at hd
  rw [mfderiv_id] at hd
  exact fun v => ⟨_,DFunLike.congr_fun hd.symm v⟩

theorem transport_d (x : Domain X.base) (v : V(X)) :
    D M(X).model M(Y).model (transport f) (X.realization.e x) (X.derivative x v) =
    Y.derivative ((geometric f).val.map x) ((geometric f).val.d x v) := by
  have h₁ := mfderiv_comp x (transport_regular f (X.realization.e x)) (X.realization.regular x)
  have h₂ := mfderiv_comp x (Y.realization.regular ((geometric f).val.map x))
    ((geometric f).val.smooth.mdifferentiable (by simp) x)
  have hh : transport f ∘ X.realization.e = Y.realization.e ∘ (geometric f).val.map :=
    funext (transport_apply f)
  change (D V(X) M(Y).model (transport f ∘ X.realization.e) x) =
    (D M(X).model M(Y).model (transport f) (X.realization.e x)).comp (X.derivative x) at h₁
  rw [hh] at h₁
  exact (DFunLike.congr_fun h₁.symm v).trans (DFunLike.congr_fun h₂ v)

theorem transport_holomorphic : MDifferentiable J(M(X)) J(M(Y)) (transport f) := by
  intro y
  obtain ⟨x,rfl⟩ := X.realization.e.surjective y
  apply (complex_iff _ (transport_regular f (X.realization.e x))).mpr
  intro v
  obtain ⟨a,rfl⟩ := X.derivative_onto x v
  change D M(X).model M(Y).model (transport f) (X.realization.e x)
    (Complex.I • X.derivative x a) =
    Complex.I • D M(X).model M(Y).model (transport f) (X.realization.e x) (X.derivative x a)
  have hc : X.derivative x ((inducedJ (monodromyBundle X.base) X.reduction.H).J x a) =
      Complex.I • X.derivative x a := X.realization.complex x a
  rw [← hc,transport_d f x a]
  exact (transport_d f x ((inducedJ (monodromyBundle X.base) X.reduction.H).J x a)).trans
    ((congrArg (Y.derivative ((geometric f).val.map x)) ((geometric_higgs f).1 x a)).trans
      (Y.realization.complex _ _))

theorem transport_theta (x : M(X).carrier) (v : K.S.model) :
    mfderiv J(M(X)) J(M(Y)) (transport f) x (X.realization.obj.theta x v) =
      Y.realization.obj.theta (transport f x) v := by
  obtain ⟨x,rfl⟩ := X.realization.e.surjective x
  have hdu := d_complex (M := M(X)) (N := M(Y)) _ (transport_regular f (X.realization.e x))
    (transport_holomorphic f _) (X.realization.obj.theta (X.realization.e x) v)
  let b := ((realHiggs (monodromyBundle X.base) X.reduction.θ).theta x v).val
  have hx : (X.realization.obj.theta (X.realization.e x) v : M(X).model) = X.derivative x b :=
    (X.realization.field x v).symm
  change (mfderiv J(M(X)) J(M(Y)) (transport f) (X.realization.e x)
    (X.realization.obj.theta (X.realization.e x) v) : M(Y).model) = _
  refine hdu.trans ?_
  rw [hx,transport_d f x b,transport_apply]
  exact (congrArg (Y.derivative ((geometric f).val.map x))
    (congrArg Subtype.val ((geometric_higgs f).2 x v))).trans (Y.realization.field _ _)

def lift : HiggsMorphisms.Hom X.realization.obj Y.realization.obj where
  map := ⟨transport f,transport_holomorphic f⟩
  «over» x := by
    obtain ⟨x,rfl⟩ := X.realization.e.surjective x
    change Y.realization.obj.projection (transport f (X.realization.e x)) = _
    rw [transport_apply,Y.realization.projects,X.realization.projects]
    exact (geometric f).val.over_apply x
  intertwines := transport_theta f

abbrev realize (X : Endpoint K) : X.base.Total ≃ M(X).carrier :=
  ((atlas K).identity X.base).trans X.realization.e

theorem lift_total (t : X.base.Total) :
    (lift f).map (X.realize t) = Y.realize (f.val.onTotal t) :=
  (transport_apply f _).trans (congrArg Y.realization.e (geometric_total f t))

def functor (K : KahlerBase.{0}) : Endpoint K ⥤ HiggsMorphisms.Object K.S where
  obj X := X.realization.obj
  map f := lift f
  map_id X := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := X.realize.surjective x
    rw [lift_total]
    exact Quot.inductionOn t fun _ => rfl
  map_comp {X Y Z} f g := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := X.realize.surjective x
    change (lift (f ≫ g)).map _ = (lift g).map ((lift f).map _)
    rw [lift_total,lift_total,lift_total]
    exact Quot.inductionOn t fun _ => rfl

instance faithful (K : KahlerBase.{0}) : (functor K).Faithful where
  map_injective {X Y f g} h := by
    apply Subtype.ext
    apply AdmissibleCategory.onTotal_injective X.base Y.base
    funext t
    have he := congrArg (fun a : HiggsMorphisms.Hom X.realization.obj Y.realization.obj =>
      a.map (X.realize t)) h
    exact Y.realize.injective ((lift_total f t).symm.trans (he.trans (lift_total g t)))

/-- Forget the choices of the source metric, reduction and holomorphic atlas.
The admissible morphism sets are preserved exactly. -/
def forget (K : KahlerBase.{0}) : Endpoint K ⥤ ReductiveOfKahlerType K where
  obj X := X.base
  map f := f

instance forget_full (K : KahlerBase.{0}) : (forget K).Full where
  map_surjective f := ⟨f,rfl⟩

instance forget_faithful (K : KahlerBase.{0}) : (forget K).Faithful where
  map_injective := fun h => h

theorem onTotal (t : X.base.Total) :
    (HiggsMorphisms.Hom.map ((functor K).map f)) (X.realize t) =
      Y.realize (f.val.onTotal t) := lift_total f t

/-- The functorial action is realized by the specific degree-zero morphism
in Theorem 1.13, for the coupling forms determined by the reductions. -/
theorem realizes_degree_zero :
    ∃ a : X.reduction.HiggsMaps Y.reduction X.metric X.reg,
      a = X.reduction.admissible Y.reduction X.metric X.reg X.power f ∧
      ∀ x, (HiggsMorphisms.Hom.map ((functor K).map f)) (X.realization.e x) =
        Y.realization.e (a.val.map x) :=
  ⟨geometric f,rfl,transport_apply f⟩

end Endpoint
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
