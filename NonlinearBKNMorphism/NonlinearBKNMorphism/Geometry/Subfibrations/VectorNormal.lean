import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeNormal
import NonlinearBKNMorphism.Geometry.Subfibrations.FullRankInclusion

/-! The relative tangent and normal spaces of a vector subbundle
inclusion in its ambient frame, including the quotient projection. -/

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
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {I : TotalJ P}

namespace ImmersedFamily
local notation "D" => B × W
variable {F : ImmersedFamily I (B × W) T}
local notation "A" => B × V
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections
open NonlinearHodge.PaperGeometry

namespace InclusionAtlas

variable (C : InclusionAtlas (W := W) (V := V) (I := I) (T := T) F)
  {s : S} {x : T}

private theorem first_zero (h : P.f (F.u x) = s) (a : P.T10 (F.u x)) :
    (C.targetD s x (F.rep x a)).1 = 0 := by
  rw [C.proj h]
  exact (realVertical P (F.u x) a).property

private def read (h : P.f (F.u x) = s) : P.T10 (F.u x) →ₗ[ℂ] V where
  toFun a := (C.targetD s x (F.rep x a)).2
  map_add' a b := by rw [F.rep_add,map_add]; rfl
  map_smul' z a := by
    have hc : C.targetD s x (I.endomorphism (F.u x) (F.rep x a)) =
        Complex.I • C.targetD s x (F.rep x a) := (C.e s).cr _ (C.dst s x h) _
    change (C.targetD s x (F.rep x (z • a))).2 = z • _
    rw [F.rep_smul,map_add,map_smul,map_smul,hc,complex_smul_split z]
    rfl

/-- Evaluation in the ambient frame identifies the entire pulled-back
vertical (1,0) tangent space with the original vector space. -/
def evaluation (h : P.f (F.u x) = s) : P.T10 (F.u x) ≃ₗ[ℂ] V := by
  apply LinearEquiv.ofBijective (C.read h)
  constructor
  · intro a b hab
    exact F.rep_injective x (C.injective h (Prod.ext
      ((C.first_zero h a).trans (C.first_zero h b).symm) hab))
  · intro v
    have he := C.dst s x h
    have hsur := (C.e s).right ((C.e s).e.map_source he)
    rw [(C.e s).e.left_inv he] at hsur
    obtain ⟨w,hw⟩ := hsur.surjective (0,v)
    have hv : w ∈ verticalSpace B V P.f (F.u x) :=
      (C.proj h w).symm.trans (congrArg Prod.fst hw)
    exact ⟨graph10 P (F.u x) ⟨w,hv⟩,congrArg Prod.snd hw⟩

theorem evaluation_apply (h : P.f (F.u x) = s) (a : P.T10 (F.u x)) :
    C.evaluation h a = (C.targetD s x (F.rep x a)).2 := rfl

theorem tangent_iff (h : P.f (F.u x) = s) (a : P.T10 (F.u x)) :
    a ∈ F.tangent10 x ↔ C.evaluation h a ∈ C.subspace s := by
  rw [F.mem_tangent10,C.tangent h,C.first_zero h,eq_self_iff_true, true_and,C.evaluation_apply]

theorem tangent_map (h : P.f (F.u x) = s) :
    (F.tangent10 x).map (C.evaluation h).toLinearMap = C.subspace s := by
  ext v
  obtain ⟨a,rfl⟩ := (C.evaluation h).surjective v
  rw [← C.tangent_iff h]
  exact ⟨by rintro ⟨b,hb,he⟩; exact (C.evaluation h).injective he ▸ hb,
    fun ha => ⟨a,ha,rfl⟩⟩

/-- The quotient of the vertical tangent by the image of the relative
differential is the classical fiber quotient. -/
def normal (h : P.f (F.u x) = s) : F.normal10 x ≃ₗ[ℂ] V ⧸ C.subspace s :=
  Submodule.Quotient.equiv _ _ (C.evaluation h) (C.tangent_map h)

theorem normal_projection (h : P.f (F.u x) = s) (a : P.T10 (F.u x)) :
    C.normal h ((F.tangent10 x).mkQ a) = (C.subspace s).mkQ (C.evaluation h a) := rfl

include C in
theorem normal_rank (h : P.f (F.u x) = s) :
    Module.finrank ℂ (F.normal10 x) = Module.finrank ℂ V - Module.finrank ℂ W := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  rw [(C.normal h).finrank_eq,Submodule.finrank_quotient,C.rank]

end InclusionAtlas
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
