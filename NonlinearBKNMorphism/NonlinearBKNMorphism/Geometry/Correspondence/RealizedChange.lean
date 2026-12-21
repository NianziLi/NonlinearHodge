import NonlinearBKNMorphism.Geometry.Correspondence.RealizedTransport

/-!
# Independence of the smooth realization of a fixed reduction

The identity map on the suspension induces a holomorphic Higgs
isomorphism between any two realizations. If one is smooth for the
original real atlas then every realization of that reduction is smooth.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization

open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Bochner SmoothMorphism Coupling.Global
open scoped Manifold ContDiff

attribute [local instance] functorReal functorTower functorManifold functorConnected
  chartsModule chartsTower

set_option maxHeartbeats 1200000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    {c : Reduction.{0,0} L}
    (X Z : Realization c)

local notation "P" => monodromyBundle L
local notation "I₁" => inducedJ P c.H
local notation "T₁" => realHiggs P c.θ
local notation "J(" A ")" => 𝓘(ℂ,ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A)))
local notation "R(" A ")" => 𝓘(ℝ,ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A)))
local notation "U(" A ")" => ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A))
local notation "S(" A ")" => ComplexManifold.carrier (HiggsMorphisms.Object.total (Realization.obj A))
local notation "V" => TangentModel L

private def realId (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier] :
    SmoothMorphism (monodromyBundle L) (monodromyBundle L) where
  map := id
  smooth := contMDiff_id
  «over» := rfl

private theorem realId_higgs (c : Reduction.{0,0} L) :
    (realId L).IsHiggs (inducedJ P c.H) (inducedJ P c.H) (realHiggs P c.θ) (realHiggs P c.θ) := by
  have hd (x : Domain L) (v : V) : ((realId L).d x v : V) = v := by
    change mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (id : Domain L → Domain L) x v = _
    rw [mfderiv_id]
    rfl
  constructor
  · intro x v
    exact (hd x _).trans (congrArg ((inducedJ P c.H).J x) (hd x v).symm)
  · intro x v
    apply Subtype.ext
    exact hd _ _

/-- The identity of the underlying suspension in the two realizations. -/
def change : HiggsMorphisms.Hom X.obj Z.obj := X.toHom Z (realId L) (realId_higgs c)

theorem change_apply (x : Domain L) : (X.change Z).map (X.e x) = Z.e x :=
  X.toHom_apply Z (realId L) (realId_higgs c) x

def changeIso : X.obj ≅ Z.obj where
  hom := X.change Z
  inv := Z.change X
  hom_inv_id := by
    apply HiggsMorphisms.Hom.ext
    intro y
    obtain ⟨x,rfl⟩ := X.e.surjective y
    change (Z.change X).map ((X.change Z).map (X.e x)) = X.e x
    rw [change_apply,change_apply]
  inv_hom_id := by
    apply HiggsMorphisms.Hom.ext
    intro y
    obtain ⟨x,rfl⟩ := Z.e.surjective y
    change (X.change Z).map ((Z.change X).map (Z.e x)) = Z.e x
    rw [change_apply,change_apply]

theorem smooth_of_same_reduction (hZ : Z.Smooth) : X.Smooth := by
  constructor
  · have he : ⇑X.e = (Z.change X).map ∘ Z.e := funext fun x => (Z.change_apply X x).symm
    rw [he]
    exact (real_smooth (Z.change X).map.holomorphic).comp hZ.1
  · have he : ⇑X.e.symm = Z.e.symm ∘ (X.change Z).map := by
      funext y
      obtain ⟨x,rfl⟩ := X.e.surjective y
      rw [Function.comp_apply,change_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rw [he]
    exact hZ.2.comp (real_smooth (X.change Z).map.holomorphic)

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization
