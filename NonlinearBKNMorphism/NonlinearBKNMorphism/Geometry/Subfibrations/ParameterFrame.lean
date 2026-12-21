import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFrame
import NonlinearBKNMorphism.Geometry.Subfibrations.VariableBracket

/-! Varying families of generators for a smooth Hamiltonian bundle. The parameter
space is finite dimensional, but the family need not lie in a finite dimensional
space of fields. -/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance pvarModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pvarModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pvarSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pvarSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


open Graphs VectorField GeometricData
variable (m : FiberComoment B V P.f)
local notation "μ" => comoment P p m hp


local notation "J" => ℝ × D
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Smoothness of the comoment on smooth families of domain sections. The
parameter varies independently of the point on the original total space. -/
def SmoothComoment (D : Type u) (M : Type a) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace M] [ChartedSpace D M] : Prop :=
  ∀ (s : S) (y : M) (F : M → (x : X) → TangentSpace IX x),
    (∀ z, m.Admissible (F z) s) →
    (∀ x, P.f x = s → ContMDiffAt ((𝓘(ℝ,D)).prod IX) (ModelWithCorners.tangent IX) ∞
      (fun t : M × X => (⟨t.2,F t.1 t.2⟩ : TangentBundle IX X)) (y,x)) →
    ∀ x, P.f x = s → ContMDiffAt ((𝓘(ℝ,D)).prod IX) IR ∞
      (fun t : M × X => m.value (F t.1) t.2) (y,x)

/-- Around y the contraction of a family with the parameter at y is
fixed. The remaining coordinates can multiply freely varying fields. -/
structure ParameterFrame (hp : ContMDiff IM IS ∞ p) (y : M) (A : C → E) where
  family : M → (x : X) → J →ₗ[ℝ] TangentSpace IX x
  admissible : ∀ z w, m.Admissible (fun x => family z x w) (p y)
  regular : ∀ w x, P.f x = p y → ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞
    (fun t : M × X => (⟨t.2,family t.1 t.2 w⟩ : TangentBundle IX X)) (y,x)
  coeff : M → J
  smooth : ContMDiffAt IM 𝓘(ℝ,J) ∞ coeff y
  fixed : ∀ z x, family z x (coeff y) = family y x (coeff y)
  read : letI := atlas P p hp
         ∀ᶠ z in 𝓝 y, ∀ t : C, π₁ t = z →
           realD E (B × V) π₂ t (A t) = family z t.val.2 (coeff z)

def ParameterFrames : Prop :=
  letI := atlas P p hp
  letI := manifold P p hp
  ∀ r (A : C → E), (μ).Admissible A r → ∀ y, y ∈ (chartAt D r).source →
    Nonempty (ParameterFrame P p m hp y A)

namespace ParameterFrame

variable {P p m hp} {y : M} {A : Cartesian p P.f → D × V} (d : ParameterFrame P p m hp y A)
def potential (z : M) (x : X) : J →L[ℝ] ℝ := by
  classical
  by_cases h : P.f x ∈ (chartAt B (p y)).source
  · let T : J →ₗ[ℝ] ({u : X // P.f u = P.f x} → B × V) :=
      { toFun := fun w u => d.family z u.val w
        map_add' := fun a b => funext fun u => map_add _ _ _
        map_smul' := fun a b => funext fun u => map_smul (d.family z u.val) a b }
    exact ((m.μ x).comp (T.codRestrict (m.space (P.f x))
      (fun w => (d.admissible z w x h).2))).toContinuousLinearMap
  · exact 0

omit [T2Space M] [SecondCountableTopology M] in
theorem potential_eq (z : M) (x : X) (hx : P.f x ∈ (chartAt B (p y)).source) (w : J) :
    d.potential z x w = m.value (fun u => d.family z u w) x := by
  rw [potential,dite_eq_left hx,FiberComoment.value_eq _ _ (d.admissible z w x hx).2]
  rfl

omit [T2Space M] [SecondCountableTopology M] in
theorem read_at (t : C) (ht : π₁ t = y) :
    letI := atlas P p hp
    ∀ᶠ z in 𝓝 t, Global.D E (B × V) π₂ z (A z) = d.family (π₁ z) (π₂ z) (d.coeff (π₁ z)) := by
  let _ := atlas P p hp
  subst y
  filter_upwards [((Cartesian.smooth P p hp).left t).continuousAt.eventually d.read] with z hz
  exact hz z rfl

omit [T2Space M] [SecondCountableTopology M] in
theorem value_at (t : C) (ht : π₁ t = y) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ r, (μ).Admissible A r → y ∈ (chartAt D r).source →
    (μ).value A =ᶠ[𝓝 t] fun z => d.potential (π₁ z) (π₂ z) (d.coeff (π₁ z)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r ha hr
  subst y
  have hx : P.f (π₂ t) ∈ (chartAt B (p (π₁ t))).source := by
    change P.f t.val.2 ∈ _
    rw [← t.property]
    exact mem_chart_source _ _
  filter_upwards [((Cartesian.smooth P p hp).left t).continuousAt.eventually d.read,
    ((Cartesian.smooth P p hp).left t).continuousAt.eventually ((chartAt D r).open_source.eventually_mem hr),
    ((P.smooth.comp (Cartesian.smooth P p hp).right) t).continuousAt.eventually
      ((chartAt B (p (π₁ t))).open_source.eventually_mem hx)] with z hz hzr hzx
  have k : pushField P p hp z.val.1 z.property (FiberComoment.along π₁ A z.val.1) =
      FiberComoment.along P.f (fun x => d.family z.val.1 x (d.coeff z.val.1)) (P.f z.val.2) :=
    funext fun x => hz (onFiber P p z.val.1 z.property x).val rfl
  change (μ).value A z = d.potential (π₁ z) (π₂ z) (d.coeff (π₁ z))
  rw [d.potential_eq _ _ hzx,FiberComoment.value_eq _ _ (ha z hzr).2,
    FiberComoment.value_eq _ _ (d.admissible _ _ _ hzx).2]
  exact congrArg (m.μ z.val.2) (Subtype.ext k)


end ParameterFrame
end NonlinearBKNMorphism.Subfibrations.Cartesian
