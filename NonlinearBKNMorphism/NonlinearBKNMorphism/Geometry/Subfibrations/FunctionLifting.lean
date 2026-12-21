import NonlinearBKNMorphism.Geometry.Subfibrations.FunctionCoordinates
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianPotential

/-! Reading a smooth section of the Hamiltonian domain using potentials on the fixed fiber. -/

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
local instance fCoordModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance fCoordModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance fCoordSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fCoordSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "K" => ContMDiffMap 𝓘(ℝ,V) 𝓘(ℝ,ℝ) Y ℝ ∞

open Set

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)

include tr in
theorem coordinates_of_potential [PreconnectedSpace Y]
    (r y : M) (hy : y ∈ (chartAt D r).source)
    (O : Set S) (F : (x : X) → K →ₗ[ℝ] TangentSpace IX x)
    (ho : IsOpen O) (hs : p y ∈ O) (hu : p y ∈ U)
    (adm : ∀ w, m.Admissible (fun x => F x w) (p y))
    (recovers : ∀ z, z ∈ O → ∀ (hz : z ∈ U) (w : K) (A : {x // P.f x = z} → B × V),
      (∀ x, Global.D (B × V) B P.f x.val (A x) = 0) →
      (∀ o, Global.D V ℝ w o = (RealFiber.sliceOfTrivialization P g H tr hz).contraction A o) →
      ∀ x, F x.val w = A x)
    (reg : ∀ b : M → K, (∀ v, ContMDiffAt ((IV).prod IM) IR ∞
      (fun t : Y × M => b t.2 t.1) (v,y)) →
      ∀ x, P.f x ∈ O → ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞
        (fun t : M × X => (⟨t.2,F t.2 (b t.1)⟩ : TangentBundle IX X)) (y,x)) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : C → E, (μ).Admissible A r →
      (∀ᶠ z in 𝓝 y, pushField P p hp z rfl (FiberComoment.along π₁ A z) ∈
        exactDomain P g H (p z)) →
      Nonempty (FunctionCoordinates P p m hp y A) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A ha he
  obtain ⟨x,hx⟩ := P.surjective (p y)
  let o := (e x).2
  obtain ⟨a,hd,_,hv⟩ := exists_push_potential_of_eventually P p hp g H m tr o r y hy hu A ha he
  refine ⟨⟨F,adm,fun b hb u h => reg b hb u (by rw [h]; exact hs),a,hd,?_⟩⟩
  filter_upwards [hv,(hp y).continuousAt.eventually (ho.eventually_mem hs),
    (chartAt D r).open_source.eventually_mem hy] with z hz hzO he'
  intro t ht w hw
  obtain ⟨hzU,hz'⟩ := hz
  let Z := pushField P p hp z rfl (FiberComoment.along π₁ A z)
  have h₁ : Z ∈ m.space (p z) := by
    subst z
    exact (ha t he').2.2 _ rfl
  have h₂ := recovers (p z) hzO hzU w Z (m.vertical _ _ h₁) (by
    rw [show (⇑w : Y → ℝ) = fun v => a (v,z) from funext hw]
    exact hz')
  obtain ⟨⟨b,q⟩,hb⟩ := t
  change b = z at ht
  subst b
  exact (h₂ ⟨q,hb.symm⟩).symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
