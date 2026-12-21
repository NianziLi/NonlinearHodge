import NonlinearBKNMorphism.Geometry.Vertical.MixedBracket
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalCharts

/-!
# Projection of the mixed bracket

The construction on the total space uses only the quotient Dolbeault
operator. Integrability of the fibers provides a product chart at every
point, so no choice of horizontal distribution is needed.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex Graphs Subfibrations

local instance smBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (D : QuotientDbar P) {x : X} (A : (q : X) → antiPlane P D q) (U : (q : X) → P.T10 q)

/-- Vertical projection along the full (0,1) tangent subspace. -/
def BracketValue (x : X) (u : P.T10 x) : Prop :=
  ∃ b : ComplexTangent B V x,
    IsCommutator (fun y => (A y).val) (fun y => (U y).val) x b ∧
    b - u.val ∈ antiPlane P D x

/-- Lemma 2.11 for the original scalar-germ definition of the bracket. -/
theorem mixed_bracket_in (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    BracketIn B V (fun y => (A y).val) (fun y => (U y).val) x
      (P.T10 x ⊔ antiPlane P D x) := by
  obtain ⟨C,h⟩ := product_at P x
  obtain ⟨b,hb,he⟩ := bracket_value C D A U h hA hU
  let a := (C.frame h).symm (canonical (E := B × V) C D id U x
    (vr (A x).val) (vi (A x).val))
  exact ⟨⟨b,Submodule.mem_sup.mpr ⟨a.val,a.property,_,he,add_sub_cancel _ _⟩⟩,hb⟩

theorem bracket_value_iff (C : ProductChart P W) (h : x ∈ C.c.source)
    (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : P.T10 x) :
    BracketValue D A U x a ↔ C.frame h a = canonical (E := B × V) C D id U x
      (vr (A x).val) (vi (A x).val) := by
  obtain ⟨b,hb,he⟩ := bracket_value C D A U h hA hU
  constructor
  · rintro ⟨d,hd,ha⟩
    have eq := commutator_unique C _ _ h hd hb
    subst d
    have h₁ := ((projection_iff C D h b _).mp he).2
    rw [LinearEquiv.apply_symm_apply] at h₁
    exact ((projection_iff C D h b _).mp ha).2.symm.trans h₁
  · intro ea
    rw [← ea,LinearEquiv.symm_apply_apply] at he
    exact ⟨b,hb,he⟩

def verticalDbar (x : X) (a : antiPlane P D x) : P.T10 x :=
  let C := (product_at P x).choose
  (C.frame (product_at P x).choose_spec).symm
    (canonical (E := B × V) C D id U x (vr a.val) (vi a.val))

/-- Definition 2.12 determines the derivative uniquely. The value is
independent of any extension of the first argument. -/
theorem verticalDbar_iff (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : P.T10 x) :
    BracketValue D A U x a ↔ a = verticalDbar D U x (A x) := by
  rw [bracket_value_iff D A U _ (product_at P x).choose_spec hA hU a]
  exact (LinearEquiv.eq_symm_apply _).symm

theorem verticalDbar_framed (C : ProductChart P W) (h : x ∈ C.c.source)
    (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    C.frame h (verticalDbar D U x (A x)) =
      canonical (E := B × V) C D id U x (vr (A x).val) (vi (A x).val) :=
  (bracket_value_iff D A U C h hA hU _).mp ((verticalDbar_iff D A U hA hU _).mpr rfl)

end NonlinearBKNMorphism.Vertical.Native
