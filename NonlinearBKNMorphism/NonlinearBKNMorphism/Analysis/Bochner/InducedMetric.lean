import NonlinearBKNMorphism.Analysis.Bochner.SymplecticLift

/-!
# The metric and the unique lift determined by an inducing form

The general construction only uses the Kähler condition on each fiber.
Closedness on the total space additionally implies parallel transport
preserves the fiber forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SymplecticLift

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42


universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {Ω : Subfibrations.TwoForm (B × V) X}

open Sections Subfibrations.RestrictedMetric
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open private relativeForm from NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "W" => (fun x => bilinear (val Ω x))

def Restricts (g : FiberwiseKahlerMetric P) (Ω : Subfibrations.TwoForm (B × V) X) :=
  ∀ x (v w : verticalSpace B V P.f x), val Ω x ![v.val,w.val] = g.omegaRel.form x v w

theorem Restricts.positive {g : FiberwiseKahlerMetric P} (hr : Restricts g Ω) :
    Positive P Ω := by
  intro x v hv
  rw [hr]
  exact (g.kahler (P.f x) ⟨x,rfl⟩).1 v hv

theorem unique {g : FiberwiseKahlerMetric P} {H K : RealConnection B V P.f}
    (h : Induces g H W) (k : Induces g K W) : H = K := by
  have eq : H.lift = K.lift := by
    funext x
    apply LinearMap.ext
    intro b
    let v : verticalSpace B V P.f x := ⟨H.lift x b - K.lift x b,by
      change bundleD (B := B) (V := V) P.f x _ = 0
      rw [map_sub,H.right,K.right,sub_self]⟩
    have hv : v = 0 := by
      by_contra hn
      apply ((g.kahler (P.f x) ⟨x,rfl⟩).1 v hn).ne'
      rw [← h.restricts]
      change bilinear (val Ω x) (H.lift x b - K.lift x b) (P.J x v).val = 0
      erw [map_sub,LinearMap.sub_apply,h.orthogonal,k.orthogonal,sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val hv)
  cases H
  cases K
  congr

/-- An inducing form determines the orthogonal lift uniquely. -/
theorem induced {g : FiberwiseKahlerMetric P} (hs : Subfibrations.SmoothTwo Ω)
    (hr : Restricts g Ω) : ∃! H : RealConnection B V P.f, Induces g H W := by
  obtain ⟨H,hH⟩ := exists_connection hr.positive hs
  have h : Induces g H W := ⟨fun x => bilinear_isAlt (val Ω x),hr,hH⟩
  exact ⟨H,h,fun _ h' => unique h' h⟩

theorem vertical_type {D : QuotientDbar P}
    (ht : Subfibrations.TypeEleven (quotientJ P D) Ω)
    (x : X) (v w : verticalSpace B V P.f x) :
    val Ω x ![(P.J x v).val,(P.J x w).val] = val Ω x ![v.val,w.val] := by
  erw [← inducedJ_vertical P D x v, ← inducedJ_vertical P D x w]
  exact ht x v.val w.val

/-- Restriction to the actual relative tangent bundle. -/
def verticalForm (D : QuotientDbar P) (hs : Subfibrations.SmoothTwo Ω)
    (ht : Subfibrations.TypeEleven (quotientJ P D) Ω) : SmoothRelativeOneOneForm P :=
  relativeForm P Ω hs (vertical_type ht)

/-- Smooth forms with Kähler restrictions require no global closedness. -/
def restrictedMetric (D : QuotientDbar P) (hs : Subfibrations.SmoothTwo Ω)
    (ht : Subfibrations.TypeEleven (quotientJ P D) Ω)
    (hk : ∀ s, IsKahlerOnFiber P (verticalForm D hs ht) s) : FiberwiseKahlerMetric P :=
  ⟨verticalForm D hs ht,hk⟩

theorem restricts_metric (D : QuotientDbar P) (hs : Subfibrations.SmoothTwo Ω)
    (ht : Subfibrations.TypeEleven (quotientJ P D) Ω)
    (hk : ∀ s, IsKahlerOnFiber P (verticalForm D hs ht) s) :
    Restricts (restrictedMetric D hs ht hk) Ω := fun _ _ _ => rfl

theorem closed_induces (D : QuotientDbar P) (hs : Subfibrations.SmoothTwo Ω)
    (hc : Subfibrations.ClosedTwo Ω) (ht : Subfibrations.TypeEleven (quotientJ P D) Ω)
    (hp : Positive P Ω) :
    ∃ (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f),
      Induces g H W ∧ PreservesFiberForm g H := by
  let g := fiberMetric P Ω hs hc (vertical_type ht) hp
  have hr : Restricts g Ω := fun _ _ _ => rfl
  obtain ⟨H,h,_⟩ := induced hs hr
  exact ⟨g,H,h,preserves_of_closed P Ω hs hc h⟩

end NonlinearBKNMorphism.Bochner.SymplecticLift
