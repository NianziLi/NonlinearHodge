import NonlinearBKNMorphism.Geometry.Correspondence.RealizedTransport

/-!
# The underlying map of a holomorphic Higgs morphism

Both differential identities can be read on the real total spaces by
cancelling the target realization's injective derivative. With smooth
identifications this gives a smooth Higgs morphism in the original
real atlases for every holomorphic Higgs morphism.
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

theorem isHiggs_of_commutes (f : SmoothMorphism P Q) (F : HiggsMorphisms.Hom X.obj Y.obj)
    (he : ∀ x, F.map (X.e x) = Y.e (f.map x)) :
    f.IsHiggs I₁ I₂ T₁ T₂ := by
  have hr : MDifferentiable R(X) R(Y) F.map :=
    (real_smooth F.map.holomorphic).mdifferentiable (by simp)
  have hd := X.map_derivative Y f F.map hr he
  constructor
  · intro x v
    apply Y.derivative_injective (f.map x)
    have hc := (complex_iff _ (hr (X.e x))).mp (F.map.holomorphic (X.e x)) (X.derivative x v)
    have hx : X.derivative x ((I₁).J x v) = Complex.I • X.derivative x v := X.complex x v
    change D U(X) U(Y) F.map (X.e x) (Complex.I • X.derivative x v) =
      Complex.I • D U(X) U(Y) F.map (X.e x) (X.derivative x v) at hc
    refine (hd x ((I₁).J x v)).symm.trans ?_
    rw [hx,hc,hd x v]
    exact (Y.complex _ _).symm
  · intro x v
    apply Subtype.ext
    change (f.d x ((T₁).theta x v).val : W) = ((T₂).theta (f.map x) v).val
    apply Y.derivative_injective (f.map x)
    let b := ((T₁).theta x v).val
    have hx : X.derivative x b = (X.obj.theta (X.e x) v : U(X)) := X.field x v
    have hd' := d_complex (M := X.obj.total) (N := Y.obj.total) _
      (hr (X.e x)) (F.map.holomorphic _) (X.obj.theta (X.e x) v)
    refine (hd x b).symm.trans ?_
    rw [hx]
    refine hd'.symm.trans ?_
    refine (show (_ : U(Y)) = _ from F.intertwines (X.e x) v).trans ?_
    rw [he]
    exact (Y.field _ _).symm

variable (hX : X.Smooth) (hY : Y.Smooth)

/-- Conjugate a holomorphic arrow back to the real path suspensions. -/
def underlying (F : HiggsMorphisms.Hom X.obj Y.obj) : SmoothMorphism P Q where
  map := Y.e.symm ∘ F.map ∘ X.e
  smooth := hY.2.comp ((real_smooth F.map.holomorphic).comp hX.1)
  «over» := by
    funext x
    change (Q).f (Y.e.symm (F.map (X.e x))) = _
    rw [← Y.projects,Y.e.apply_symm_apply,F.over,X.projects]

theorem underlying_apply (F : HiggsMorphisms.Hom X.obj Y.obj) (x : Domain L) :
    F.map (X.e x) = Y.e ((X.underlying Y hX hY F).map x) :=
  (Y.e.apply_symm_apply _).symm

theorem underlying_isHiggs (F : HiggsMorphisms.Hom X.obj Y.obj) :
    (X.underlying Y hX hY F).IsHiggs I₁ I₂ T₁ T₂ :=
  X.isHiggs_of_commutes Y _ F (X.underlying_apply Y hX hY F)

private theorem smooth_ext {f g : SmoothMorphism P Q} (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

theorem underlying_toHom (f : SmoothMorphism P Q) (h : f.IsHiggs I₁ I₂ T₁ T₂) :
    X.underlying Y hX hY (X.toHom Y f h) = f := by
  apply smooth_ext
  intro x
  apply Y.e.injective
  exact (X.underlying_apply Y hX hY _ x).symm.trans (X.toHom_apply Y f h x)

theorem toHom_underlying (F : HiggsMorphisms.Hom X.obj Y.obj) :
    X.toHom Y (X.underlying Y hX hY F) (X.underlying_isHiggs Y hX hY F) = F := by
  apply HiggsMorphisms.Hom.ext
  intro z
  obtain ⟨x,rfl⟩ := X.e.surjective z
  exact (X.toHom_apply Y _ _ x).trans (X.underlying_apply Y hX hY F x).symm

/-- All smooth Higgs morphisms correspond to all holomorphic ones,
independently of any degree condition. -/
def allEquiv :
    {f : SmoothMorphism P Q // f.IsHiggs I₁ I₂ T₁ T₂} ≃ HiggsMorphisms.Hom X.obj Y.obj where
  toFun f := X.toHom Y f.val f.property
  invFun F := ⟨X.underlying Y hX hY F,X.underlying_isHiggs Y hX hY F⟩
  left_inv f := Subtype.ext (X.underlying_toHom Y hX hY f.val f.property)
  right_inv := X.toHom_underlying Y hX hY

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization
