import NonlinearBKNMorphism.Analysis.Bochner.HermitianSections
import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeNormal
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComplex

/-!
# The normal Higgs condition in relative dimension zero

The real representative of the antiholomorphic differential lies in
the vertical tangent of the ambient bundle. In the normal quotient,
its vanishing tests the antiholomorphic term of the Higgs condition.
For zero-dimensional fibres this is equivalent to pseudoholomorphicity.
-/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Bochner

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



/-- The vertical (1,0) vector representing the antiholomorphic part of du. -/
def barDifferential (x : T) (v : D) : P.T10 (F.u x) :=
  graph10 P (F.u x) ⟨(2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v))),by
    rw [LinearMap.mem_ker,map_smul,map_add,I.base,F.project,F.project,map_smul (F.π x),
      smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]⟩

omit [IsScalarTower ℝ ℂ D] in
theorem rep_barDifferential (x : T) (v : D) :
    F.rep x (F.barDifferential x v) =
      (2 : ℝ)⁻¹ • ((show A from F.du x v) + (show A from I.J (F.u x) (F.du x (Complex.I • v)))) :=
  rfl

/-- The two normal components in the actual complex quotient bundle. -/
theorem higgs_iff_normal10 (θ : HiggsTensor P) :
    F.IsHiggs θ ↔ ∀ x v,
      (F.tangent10 x).mkQ (F.barDifferential x v) = 0 ∧
      (F.tangent10 x).mkQ (graph10 P (F.u x) (θ.theta (F.u x) (F.π x v))) = 0 := by
  apply forall_congr'
  intro x
  apply forall_congr'
  intro v
  rw [F.normal10_zero,F.normal10_zero]
  rfl

theorem pseudo_iff_barDifferential :
    PseudoHolomorphic (baseComplex D T) (Cartesian.onTotal P I) F.u ↔
      ∀ x v, F.barDifferential x v = 0 := by
  change (∀ x (v : D), F.du x (Complex.I • v) = I.J (F.u x) (F.du x v)) ↔ _
  constructor
  · intro h x v
    have he : F.du x (Complex.I • v) = I.J (F.u x) (F.du x v) := h x v
    apply F.rep_injective x
    change (2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v))) = 0
    rw [he,I.square,add_neg_cancel,smul_zero]
  · intro h x v
    have he : (2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v))) = 0 :=
      congrArg (F.rep x) (h x v)
    have hz := congrArg (I.J (F.u x))
      ((smul_eq_zero.mp he).resolve_left (by norm_num))
    rw [map_add,I.square,map_zero,← sub_eq_add_neg] at hz
    exact (sub_eq_zero.mp hz).symm

variable [FiniteDimensional ℂ D]

theorem tangent10_of_relative_zero (hk : Module.finrank ℂ D = Module.finrank ℂ B) (x : T) :
    F.tangent10 x = ⊥ := by
  have hb : (F.π x).ker = ⊥ := Submodule.finrank_eq_zero.mp
    ((F.vertical_rank x).trans (by rw [hk,Nat.sub_self]))
  apply eq_bot_iff.mpr
  rintro a ⟨w,rfl⟩
  have he : w = 0 := Subtype.ext (LinearMap.ker_eq_bot.mp hb (w.property.trans (map_zero _).symm))
  rw [he,map_zero]
  exact Submodule.zero_mem _

theorem normal_holomorphic_of_relative_zero
    (hk : Module.finrank ℂ D = Module.finrank ℂ B) :
    (∀ x v, (F.tangent10 x).mkQ (F.barDifferential x v) = 0) ↔
      PseudoHolomorphic (baseComplex D T) (Cartesian.onTotal P I) F.u := by
  rw [F.pseudo_iff_barDifferential]
  exact forall_congr' fun x => forall_congr' fun v =>
    (Submodule.Quotient.mk_eq_zero _).trans (by
      rw [F.tangent10_of_relative_zero hk]
      exact Submodule.mem_bot _)

theorem IsHiggs.pseudo_of_relative_zero {θ : HiggsTensor P}
    (h : F.IsHiggs θ) (hk : Module.finrank ℂ D = Module.finrank ℂ B) :
    PseudoHolomorphic (baseComplex D T) (Cartesian.onTotal P I) F.u :=
  (F.normal_holomorphic_of_relative_zero hk).mp
    (fun x v => (((F.higgs_iff_normal10 θ).mp h) x v).1)

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
