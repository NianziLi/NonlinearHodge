import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionFunctor

/-!
# Comparing smooth and holomorphic Higgs morphisms

We identify arrows under the two chosen realizations of a path suspension.
The conjugation from smooth maps to holomorphic maps uses only the
differentiable identifications. For the converse we record separately
that the identifications are smooth in the real atlases.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Bochner SmoothMorphism Coupling.Global
open scoped Manifold ContDiff

attribute [local instance] functorReal functorTower functorManifold functorConnected
  chartsModule chartsTower

set_option maxHeartbeats 1200000

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]
    {c : Reduction.{0,0} L} {d : Reduction.{0,0} M}
    (X : Realization c) (Y : Realization d)

local notation "P" => monodromyBundle L
local notation "Q" => monodromyBundle M
local notation "I₁" => inducedJ P c.H
local notation "I₂" => inducedJ Q d.H
local notation "T₁" => realHiggs P c.θ
local notation "T₂" => realHiggs Q d.θ
local notation "J(" A ")" => 𝓘(ℂ,ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A)))
local notation "R(" A ")" => 𝓘(ℝ,ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A)))
local notation "U(" A ")" => ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A))
local notation "S(" A ")" => ComplexManifold.carrier (HiggsMorphisms.Object.total (Realization.obj A))
local notation "V" => TangentModel L
local notation "W" => TangentModel M

/-- Smooth compatibility of the real atlases in both directions. -/
def Smooth : Prop :=
  ContMDiff 𝓘(ℝ,V) R(X) ∞ X.e ∧ ContMDiff R(X) 𝓘(ℝ,V) ∞ X.e.symm

def derivative (x : Domain L) : V →L[ℝ] U(X) := D V U(X) X.e x

theorem derivative_injective (x : Domain L) : Function.Injective (X.derivative x) := by
  have hd := mfderiv_comp x (X.inverse (X.e x)) (X.regular x)
  change D V V (X.e.symm ∘ X.e) x =
    (D U(X) V X.e.symm (X.e x)).comp (X.derivative x) at hd
  rw [Equiv.symm_comp_self] at hd
  unfold D at hd
  rw [mfderiv_id] at hd
  have hl : Function.LeftInverse (D U(X) V X.e.symm (X.e x)) (X.derivative x) :=
    fun v => DFunLike.congr_fun hd.symm v
  exact hl.injective

theorem derivative_surjective (x : Domain L) : Function.Surjective (X.derivative x) := by
  have hd := mfderiv_comp (X.e x) (X.regular (X.e.symm (X.e x))) (X.inverse (X.e x))
  change D U(X) U(X) (X.e ∘ X.e.symm) (X.e x) =
    (X.derivative (X.e.symm (X.e x))).comp (D U(X) V X.e.symm (X.e x)) at hd
  rw [Equiv.self_comp_symm,Equiv.symm_apply_apply] at hd
  unfold D at hd
  rw [mfderiv_id] at hd
  exact fun v => ⟨_,DFunLike.congr_fun hd.symm v⟩

/-- Equality of the derivatives of the two ways around the comparison square. -/
theorem map_derivative (f : SmoothMorphism P Q) (F : S(X) → S(Y))
    (hr : MDifferentiable R(X) R(Y) F) (he : ∀ x, F (X.e x) = Y.e (f.map x))
    (x : Domain L) (v : V) :
    D U(X) U(Y) F (X.e x) (X.derivative x v) = Y.derivative (f.map x) (f.d x v) := by
  have h₁ := mfderiv_comp x (hr (X.e x)) (X.regular x)
  have h₂ := mfderiv_comp x (Y.regular (f.map x)) (f.smooth.mdifferentiable (by simp) x)
  have hh : F ∘ X.e = Y.e ∘ f.map := funext he
  change D V U(Y) (F ∘ X.e) x = (D U(X) U(Y) F (X.e x)).comp (X.derivative x) at h₁
  rw [hh] at h₁
  exact (DFunLike.congr_fun h₁.symm v).trans (DFunLike.congr_fun h₂ v)

def transport (f : SmoothMorphism P Q) : S(X) → S(Y) := Y.e ∘ f.map ∘ X.e.symm

theorem transport_apply (f : SmoothMorphism P Q) (x : Domain L) :
    X.transport Y f (X.e x) = Y.e (f.map x) := by simp [transport]

theorem transport_regular (f : SmoothMorphism P Q) : MDifferentiable R(X) R(Y) (X.transport Y f) :=
  Y.regular.comp ((f.smooth.mdifferentiable (by simp)).comp X.inverse)

theorem transport_holomorphic (f : SmoothMorphism P Q) (h : f.IsHiggs I₁ I₂ T₁ T₂) :
    MDifferentiable J(X) J(Y) (X.transport Y f) := by
  let F := X.transport Y f
  have hd := X.map_derivative Y f F (X.transport_regular Y f) (X.transport_apply Y f)
  intro z
  obtain ⟨x,rfl⟩ := X.e.surjective z
  apply (complex_iff _ (X.transport_regular Y f (X.e x))).mpr
  intro v
  obtain ⟨a,rfl⟩ := X.derivative_surjective x v
  change D U(X) U(Y) F (X.e x) (Complex.I • X.derivative x a) =
    Complex.I • D U(X) U(Y) F (X.e x) (X.derivative x a)
  have hc : X.derivative x ((I₁).J x a) = Complex.I • X.derivative x a := X.complex x a
  rw [← hc,hd x a]
  exact (hd x ((I₁).J x a)).trans
    ((congrArg (Y.derivative (f.map x)) (h.1 x a)).trans (Y.complex _ _))

theorem transport_theta (f : SmoothMorphism P Q) (h : f.IsHiggs I₁ I₂ T₁ T₂)
    (z : S(X)) (v : K.S.model) :
    mfderiv J(X) J(Y) (X.transport Y f) z (X.obj.theta z v) =
      Y.obj.theta (X.transport Y f z) v := by
  obtain ⟨x,rfl⟩ := X.e.surjective z
  have hd := X.map_derivative Y f _ (X.transport_regular Y f) (X.transport_apply Y f)
  let b := ((T₁).theta x v).val
  have hx : (X.obj.theta (X.e x) v : U(X)) = X.derivative x b := (X.field x v).symm
  have hdu := d_complex (M := X.obj.total) (N := Y.obj.total) _
    (X.transport_regular Y f (X.e x)) (X.transport_holomorphic Y f h _)
    (X.obj.theta (X.e x) v)
  change (mfderiv J(X) J(Y) (X.transport Y f) (X.e x) (X.obj.theta (X.e x) v) : U(Y)) = _
  refine hdu.trans ?_
  rw [hx,hd x b,transport_apply]
  exact (congrArg (Y.derivative (f.map x)) (congrArg Subtype.val (h.2 x v))).trans (Y.field _ _)

def toHom (f : SmoothMorphism P Q) (h : f.IsHiggs I₁ I₂ T₁ T₂) :
    HiggsMorphisms.Hom X.obj Y.obj where
  map := ⟨X.transport Y f,X.transport_holomorphic Y f h⟩
  «over» z := by
    obtain ⟨x,rfl⟩ := X.e.surjective z
    change Y.obj.projection (X.transport Y f (X.e x)) = _
    rw [transport_apply,Y.projects,X.projects]
    exact f.over_apply x
  intertwines := X.transport_theta Y f h

theorem toHom_apply (f : SmoothMorphism P Q) (h : f.IsHiggs I₁ I₂ T₁ T₂) (x : Domain L) :
    (X.toHom Y f h).map (X.e x) = Y.e (f.map x) := X.transport_apply Y f x

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization
