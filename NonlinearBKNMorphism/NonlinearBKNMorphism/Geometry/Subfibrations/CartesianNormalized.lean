import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianSlice
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHarmonic

/-!
# The normalized comoment on the pullback

Evaluation of the transported comoment commutes with the unchanged
fiber parameter. Consequently its normalization, Hamiltonian law,
equivariance, and parallelism require no extra data when the fibers
are compact and connected.
-/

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
local instance cnmModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cnmModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cnmSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cnmSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs GeometricData
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.RealChart

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g
local notation "μ" => comoment P p m hp

local instance cnmMeasureV : MeasurableSpace V := borel V
local instance cnmBorelV : BorelSpace V := ⟨rfl⟩
local instance cnmMeasureY : MeasurableSpace Y := borel Y
local instance cnmBorelY : BorelSpace Y := ⟨rfl⟩

omit [T2Space M] [SecondCountableTopology M] in
theorem value_transfer (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : (t : C) → TangentSpace IE t,
    FiberComoment.along π₁ A y ∈ (μ).space y →
    ∀ Z : (x : X) → TangentSpace IX x,
      pushField P p hp y rfl (FiberComoment.along π₁ A y) = FiberComoment.along P.f Z (p y) →
      ∀ t : C, π₁ t = y → (μ).value A t = m.value Z t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A hA Z e t ht
  subst y
  have e' (s : S) (hs : p t.val.1 = s) :
      pushField P p hp t.val.1 hs (FiberComoment.along π₁ A t.val.1) =
        FiberComoment.along P.f Z s := by
    subst s
    exact e
  have hm : FiberComoment.along P.f Z (P.f t.val.2) ∈ m.space (P.f t.val.2) :=
    (e' _ t.property) ▸ (hA.2 _ t.property)
  erw [FiberComoment.value_eq _ _ hA,FiberComoment.value_eq _ _ hm]
  exact congrArg (m.μ t.val.2) (Subtype.ext (e' _ t.property))

theorem normalized_pull (hn : FiberNormalized P g H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    SymplecticSlice.Normalized (slice P p hp g H) μ := by
  classical
  let _ := atlas P p hp
  let _ := manifold P p hp
  constructor
  · funext y
    apply Submodule.ext
    intro W
    rw [slice_hamiltonian]
    constructor
    · intro h
      exact ⟨h.1,by rw [← show m.space (p y) = (RealFiber.slice P g H (p y)).hamiltonians
        from congrFun hn.1 (p y)]; exact h.2 _ rfl⟩
    · rintro ⟨hv,h⟩
      refine ⟨hv,?_⟩
      intro s hs
      subst s
      rw [hn.1]
      exact h
  intro y A hA
  let W := pushField P p hp y rfl (FiberComoment.along π₁ A y)
  let Z : (x : X) → TangentSpace IX x := fun x =>
    if h : P.f x = p y then W ⟨x,h⟩ else 0
  have e : W = FiberComoment.along P.f Z (p y) := by
    funext x
    simp [FiberComoment.along,Z,x.property]
  have hm : FiberComoment.along P.f Z (p y) ∈ m.space (p y) := e ▸ (hA.2 _ rfl)
  have ev : (μ).value A ∘ (slice P p hp g H y).incl =
      m.value Z ∘ (RealFiber.slice P g H (p y)).incl := by
    funext z
    exact value_transfer P p hp m y A hA Z e ((slice P p hp g H y).incl z) rfl
  have con := slice_contraction P p hp g H y (FiberComoment.along π₁ A y)
  rw [ev,con]
  unfold W at e
  rw [e]
  exact hn.2 (p y) Z hm

variable [ConnectedSpace Y]

theorem proper_laws (hn : FiberNormalized P g H m)
    (pr : IsProperMap P.f) (hw : PreservesFiberForm g H) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) g₁ μ ∧ (μ).Parallel L ∧ Equivariant (P := Q) g₁ μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  cases isEmpty_or_nonempty M with
  | inl e =>
    exact ⟨fun y => isEmptyElim y,fun y => isEmptyElim y,fun y => isEmptyElim y⟩
  | inr h =>
    let _ := RealFiber.compact P pr (p (Classical.choice h))
    let G := slice P p hp g H
    obtain ⟨m',⟨hm',hv,ha,he⟩,_⟩ := existsUnique_symplectic_comoment_real Q L g₁ G
      (metric_preserved P p hp g H hw)
    have eq : μ = m' := ((normalized_pull P p hp g H m hn).unique G).trans (hm'.unique G).symm
    rw [eq]
    exact ⟨hv,ha,equivariant_iff_fiber.mpr he⟩

variable (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
local notation "φ" => pullHiggs P p hp H θ θbar
local notation "ψ" => pullConjugate P p hp H θ θbar

include hol in
theorem proper_parallel (hn : FiberNormalized P g H m) (pr : IsProperMap P.f)
    (d : ParallelOperators g H θ θbar m) :
    letI := atlas P p hp
    letI := manifold P p hp
    ParallelOperators (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨hv,ha,he⟩ := proper_laws P p hp g H m hn pr d.preserves
  exact ⟨pullRelativePair P p hp H θ θbar d.toRelativePair,
    pull_domain P p hp H θ θbar d.conjugate hol d.domain,hv,ha,he,
    metric_preserved P p hp g H d.preserves,
    flat_pull P p hp H θ θbar d.conjugate hol d.flat,
    pseudoFlat_pull P p hp H θ θbar d.conjugate hol d.pseudo⟩

include hol in
theorem proper_geometry (hn : FiberNormalized P g H m) (pr : IsProperMap P.f)
    {Ω : TwoForm (B × V) X} (d : ComomentGeometry g H θ θbar m Ω) :
    letI := atlas P p hp
    letI := manifold P p hp
    ComomentGeometry (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ (pullTwo E π₂ Ω) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hw := RestrictedMetric.preserves_of_closed P Ω d.smooth d.closed d.induces
  obtain ⟨hv,ha,he⟩ := proper_laws P p hp g H m hn pr hw
  exact ⟨pullRelativePair P p hp H θ θbar d.toRelativePair,
    pull_domain P p hp H θ θbar d.conjugate hol d.domain,hv,ha,he,
    induced_pull P p hp g H d.induces g₁ (metric_apply P p hp g),
    SmoothTwo.pull (smooth P p hp).right d.smooth,ClosedTwo.pull (smooth P p hp).right d.closed⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
