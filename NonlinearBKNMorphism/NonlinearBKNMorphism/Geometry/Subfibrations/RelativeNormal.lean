import NonlinearBKNMorphism.Geometry.Subfibrations.SmoothFamily
import NonlinearBKNMorphism.Geometry.Correspondence.BundleLifts

/-! The actual complex subspace and normal quotient on the pulled-back
vertical (1,0) tangent, with the same real membership test as the
immersed-family criteria. -/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

namespace ImmersedFamily
variable (F : ImmersedFamily I D T)
local notation "A" => B × V

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections
open NonlinearHodge.PaperGeometry

/-- The real representative of a vertical (1,0) tangent vector, as an
ambient tangent vector. -/
def rep (x : T) (a : P.T10 (F.u x)) : A := (realVertical P (F.u x) a).val

omit [IsScalarTower ℝ ℂ D] in
theorem rep_injective (x : T) : Function.Injective (F.rep x) := by
  have h (a : P.T10 (F.u x)) : graph10 P (F.u x) (realVertical P (F.u x) a) = a := by
    obtain ⟨v,hv⟩ := a.property
    have he : realVertical P (F.u x) a = v := Subtype.ext (by change vr a.val = _; rw [hv]; rfl)
    rw [he]
    exact Subtype.ext hv.symm
  exact fun a b hab => (h a).symm.trans
    ((congrArg (graph10 P (F.u x)) (Subtype.ext hab)).trans (h b))

omit [IsScalarTower ℝ ℂ D] in
theorem rep_add (x : T) (a b : P.T10 (F.u x)) : F.rep x (a + b) = F.rep x a + F.rep x b := by
  change vr (a.val + b.val) = _
  rw [vr_add]
  rfl

omit [IsScalarTower ℝ ℂ D] in
theorem rep_smul (x : T) (z : ℂ) (a : P.T10 (F.u x)) :
    F.rep x (z • a) = z.re • F.rep x a + z.im • I.endomorphism (F.u x) (F.rep x a) := by
  have h : F.rep x (Complex.I • a) = I.endomorphism (F.u x) (F.rep x a) := by
    unfold rep TotalJ.endomorphism
    rw [realVertical_I]
    exact (I.vertical _ _).symm
  rw [← h]
  change vr (z • a.val) = z.re • vr a.val + z.im • vr (Complex.I • a.val)
  rw [vr_smul,vr_smul,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_sub,smul_neg,
    sub_eq_add_neg]

/-- The differential restricted to the holomorphic vertical tangent. -/
def vertical10 (x : T) : (F.π x).ker →ₗ[ℂ] P.T10 (F.u x) where
  toFun w := graph10 P (F.u x)
    ⟨F.du x w.val,(F.project x w.val).trans w.property⟩
  map_add' a b := by
    apply F.rep_injective x
    rw [F.rep_add]
    exact map_add (F.du x) a.val b.val
  map_smul' z a := by
    apply F.rep_injective x
    change F.rep x _ = F.rep x (z • _)
    rw [F.rep_smul]
    change F.du x (z • a.val) = z.re • F.du x a.val + z.im • I.J (F.u x) (F.du x a.val)
    rw [complex_smul_split z a.val,map_add,map_smul,map_smul]
    exact congrArg (fun v => z.re • F.du x a.val + z.im • v) (F.hol x a.val a.property)

theorem rep_vertical10 (x : T) (w : (F.π x).ker) :
    F.rep x (F.vertical10 x w) = F.du x w.val := rfl

theorem vertical10_injective (x : T) : Function.Injective (F.vertical10 x) := by
  intro w v h
  exact Subtype.ext (F.injective x (congrArg (F.rep x) h))

def tangent10 (x : T) : Submodule ℂ (P.T10 (F.u x)) := (F.vertical10 x).range

abbrev normal10 (x : T) := P.T10 (F.u x) ⧸ F.tangent10 x

theorem mem_tangent10 (x : T) (a : P.T10 (F.u x)) :
    a ∈ F.tangent10 x ↔ F.InFiber x (F.rep x a) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val,w.property,rfl⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨⟨w,hw⟩,F.rep_injective x he⟩

theorem normal10_zero (x : T) (a : P.T10 (F.u x)) :
    (F.tangent10 x).mkQ a = 0 ↔ F.InFiber x (F.rep x a) :=
  (Submodule.Quotient.mk_eq_zero _).trans (F.mem_tangent10 x a)

variable [FiniteDimensional ℂ D]

theorem rank_tangent10 (x : T) :
    Module.finrank ℂ (F.tangent10 x) = Module.finrank ℂ D - Module.finrank ℂ B :=
  (LinearEquiv.ofInjective _ (F.vertical10_injective x)).finrank_eq.symm.trans (F.vertical_rank x)

theorem rank_normal10 (x : T) [FiniteDimensional ℂ (P.T10 (F.u x))] :
    Module.finrank ℂ (F.normal10 x) =
      Module.finrank ℂ (P.T10 (F.u x)) - (Module.finrank ℂ D - Module.finrank ℂ B) := by
  rw [← F.rank_tangent10 x]
  exact Submodule.finrank_quotient _

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
