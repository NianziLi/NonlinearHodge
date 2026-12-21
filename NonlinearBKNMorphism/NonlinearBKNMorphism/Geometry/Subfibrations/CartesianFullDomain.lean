import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRepresentative
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianPotential

/-!
# The full smooth Hamiltonian domain under base change

Membership agrees with exactness on smooth representatives. The word
smooth here concerns a neighborhood of each point of one fiber, with
no extension as a family in the comoment domain required.
-/

noncomputable section
namespace NonlinearBKNMorphism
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
local instance hamFullModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance hamFullModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance hamFullSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance hamFullSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000



open Graphs Graphs.Hamiltonian
namespace Graphs.Hamiltonian

/-- The full Hamiltonian domain tested on smooth representatives only.
The equality of domains is not imposed on discontinuous fields. -/
def SmoothHamiltonianDomain (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) (m : FiberComoment B V P.f) : Prop :=
  ∀ s (A : (x : X) → TangentSpace 𝓘(ℝ,B × V) x),
    (∀ x, P.f x = s → ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,A y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x) →
    (FiberComoment.along P.f A s ∈ m.space s ↔
      FiberComoment.along P.f A s ∈ exactDomain P g H s)

theorem SmoothHamiltonianDomain.fullDomain {P : ComplexFiberBundleOver B V X S Y}
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f} {m : FiberComoment B V P.f}
    (h : SmoothHamiltonianDomain P g H m) : FullDomain g H m :=
  fun s A hs => (h s A hs).mpr

theorem smoothDomain_of_bounds {P : ComplexFiberBundleOver B V X S Y}
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f} {m : FiberComoment B V P.f}
    (h : FullDomain g H m) (he : ∀ s, m.space s ≤ exactDomain P g H s) :
    SmoothHamiltonianDomain P g H m :=
  fun s A hs => ⟨fun hw => he s hw,h s A hs⟩

end Graphs.Hamiltonian

namespace Subfibrations.Cartesian

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)


variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f)

local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "μ" => comoment P p m hp
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g

/-- Arbitrary smooth base change preserves the inclusion of all
smooth Hamiltonians in the comoment domain. -/
theorem pull_fullDomain (h : FullDomain g H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    FullDomain (P := Q) g₁ L μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y A hs ha
  obtain ⟨hv,he⟩ := (pull_exactDomain P p hp g H y (FiberComoment.along π₁ A y)).mp ha
  refine ⟨hv,fun s hys => ?_⟩
  subst s
  obtain ⟨F,hF,eq⟩ := push_representative P p hp y A hs he.1
  erw [← eq]
  exact h _ F hF (by rw [eq]; exact he)

/-- The reverse inclusion also passes to the smooth representatives of the pullback. -/
theorem pull_smooth_domain (hex : SmoothHamiltonianDomain P g H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    SmoothHamiltonianDomain Q g₁ L μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y A hs
  refine ⟨?_,pull_fullDomain P p hp g H m hex.fullDomain y A hs⟩
  intro ha
  apply (pull_exactDomain P p hp g H y _).mpr
  refine ⟨ha.1,?_⟩
  have h₀ := ha.2 _ rfl
  obtain ⟨F,hF,eq⟩ := push_representative P p hp y A hs (m.vertical _ _ h₀)
  erw [← eq]
  exact (hex _ F hF).mp (by rw [eq]; exact h₀)

/-- The pushforward of an admissible field is Hamiltonian at every parameter. -/
theorem exact_of_smooth_domain (hex : SmoothHamiltonianDomain P g H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ r (A : C → E), (μ).Admissible A r → ∀ z, z ∈ (chartAt D r).source →
      pushField P p hp z rfl (FiberComoment.along π₁ A z) ∈ exactDomain P g H (p z) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha z hz
  let x := (P.surjective (p z)).choose
  let t : C := ⟨(z,x),(P.surjective (p z)).choose_spec.symm⟩
  have h := (pull_smooth_domain P p hp g H m hex z A
    (fun u hu => (ha u (by change (Q).f u ∈ _; rwa [hu])).1)).mp (ha t hz).2
  exact ((pull_exactDomain P p hp g H z _).mp h).2

variable [PreconnectedSpace Y] {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)

include tr in
/-- Smooth function coordinates for an arbitrary admissible field,
using exactness only for smooth representatives in the original bundle. -/
theorem exists_push_coordinates_of_smooth_domain
    (hex : SmoothHamiltonianDomain P g H m) (o : Y) (r y : M)
    (hy : y ∈ (chartAt D r).source) (hu : p y ∈ U) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : (t : C) → TangentSpace IE t,
    (μ).Admissible A r →
    ∃ a : M → C^∞⟮IV,Y;IR,ℝ⟯, ContMDiff ((IV).prod IM) IR ∞ (fun q : Y × M => a q.2 q.1) ∧
      (∀ z, a z o = 0) ∧
      ∀ᶠ z in 𝓝 y, ∃ hz : p z ∈ U, ∀ w,
        Global.D V ℝ (a z) w =
          (RealFiber.sliceOfTrivialization P g H tr hz).contraction
            (pushField P p hp z rfl (FiberComoment.along π₁ A z)) w := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A ha
  obtain ⟨a,hs,h₀,h⟩ := exists_push_potential_of_eventually P p hp g H m tr o r y hy hu A ha
    (((chartAt D r).open_source.eventually_mem hy).mono
      (exact_of_smooth_domain P p hp g H m hex r A ha))
  exact ⟨fun z => ⟨fun w => a (w,z),hs.comp (contMDiff_id.prodMk contMDiff_const)⟩,hs,h₀,h⟩

end Subfibrations.Cartesian
end NonlinearBKNMorphism
