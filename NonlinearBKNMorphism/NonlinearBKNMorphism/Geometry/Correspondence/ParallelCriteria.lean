import NonlinearBKNMorphism.Geometry.Correspondence.FamilyDegrees
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift

/-!
# Flat sections and the tangential anomaly with a parallel comoment

It suffices to identify the comoment used to compute the curvature
with the given parallel one. A separate metric-preservation hypothesis
is unnecessary. A section is the case of a lift of the identity map.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance parCritBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance parCritBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance parCritBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance parCritMeasV : MeasurableSpace V := borel V
local instance parCritMeasY : MeasurableSpace Y := borel Y
local instance parCritBorelV : BorelSpace V := ⟨rfl⟩
local instance parCritBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

open SmoothMorphism Transgression

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

set_option maxHeartbeats 900000


variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
  [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]

local instance parCritD : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance parCritT : IsManifold 𝓘(ℝ,D) ∞ T := realBaseSmooth D T
local instance parCritB : MeasurableSpace B := borel B
local instance parCritS : MeasurableSpace S := borel S
local instance parCritBB : BorelSpace B := ⟨rfl⟩
local instance parCritBS : BorelSpace S := ⟨rfl⟩

variable [PreconnectedSpace Y]
    (ωT : Subfibrations.TwoForm D T)
    (hT : Subfibrations.Hermitian (baseComplex D T) ωT)

local notation "θ₀" => realHiggs P θ
local notation "n₀" => Module.finrank ℂ D
local notation "fr₀" => unitaryFrame ωT hT


namespace StableOperators
variable [T2Space T] (a : StableOperators g H θ θbar m) (hp : m.Parallel H)
    (hd : ClosedPowerOn ωT (Module.finrank ℂ D - 1))

local notation "H₀" => shiftedHorizontal P H θ θbar a.conjugate

include hp hd in
/-- Theorem 5.34 for any compact semi-Kähler source. -/
theorem immersed_anomaly (F : ImmersedFamily (inducedJ P H) D T)
    (flat : F.IsFlat H₀) :
    let j := F.jet θ₀ H₀ (verticalModel g)
    let C := Frame.sampled (fun x => RelativeJet.op (j x)) fr₀
    F.IsHiggs θ₀ ↔ (∫ x, Frame.anomaly C (fun x => RelativeJet.tangent (j x)) x
      ∂wedgeVolume ωT hT) = 0 := by
  by_cases hn : 0 < n₀
  · let c := a.degree
    have h : c.moment.Parallel H := by rw [show c.moment = m from a.degree_moment]; exact hp
    exact F.anomaly_of_power c.presentation a.conjugate c.flat c.higgs
      (verticalModel g) (connectionTwo_induces g H) ωT hT hn hd c.action.toFiberAction
      (c.vertical.canonical H) h (connectionTwo_smooth g H) flat
  have h := Nat.eq_zero_of_not_pos hn
  let _ : IsEmpty (Fin n₀) := by rw [h]; infer_instance
  exact ⟨fun _ => by simp [Frame.anomaly],fun _ => (F.empty h θ₀ H₀).2⟩

include hp hd hT in
/-- With zero relative tangent the anomaly vanishes identically. -/
theorem lift_flat_higgs (F : HolomorphicLift (inducedJ P H) D T)
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  by_cases hn : 0 < n₀
  · let c := a.degree
    have h : c.moment.Parallel H := by rw [show c.moment = m from a.degree_moment]; exact hp
    exact F.flat_to_higgs_of_power c.presentation a.conjugate (connectionTwo_induces g H)
      c.flat c.higgs (connectionTwo_smooth g H) (c.vertical.canonical H) h ωT hT hn hd
      c.action.toFiberAction flat
  exact (F.empty (Nat.eq_zero_of_not_pos hn) θ₀ H₀).2


variable (u : SmoothSection B V P.f)

/-- The identity on the base as a holomorphic projection. -/
def sectionLift (H : RealConnection B V P.f) (u : SmoothSection B V P.f) :
    HolomorphicLift (inducedJ P H) B S where
  u := u.map
  smooth := u.smooth
  π := fun _ => LinearMap.id
  projection s b := by
    rw [show P.f ∘ u.map = id from funext u.right,mfderiv_id]
    rfl

omit [PreconnectedSpace Y] in
theorem sectionLift_higgs (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
    (hu : (sectionLift H u).IsHiggs (realHiggs P θ)) :
    IsHiggsSection P u (RealConnection.quotientDbar P H) θ := by
  rw [isHiggsSection_iff, dbar_zero_iff_commutes]
  constructor
  · intro s b
    have hv := (hu s b).1
    change du u s (Complex.I • b) = (inducedJ P H).J (u.map s) (du u s b) at hv
    rw [inducedJ_eq_dolbeault H _ (RealConnection.inducesDbar P H)] at hv
    exact hv
  · intro s
    apply LinearMap.ext
    intro b
    change θ.field (u.map s) b = 0
    apply realVertical_injective P _
    exact (hu s b).2

include hp in
/-- The last implication of Theorem 4.17. Stability follows from parallelism. -/
theorem section_flat_higgs [CompactSpace S]
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hclosed : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (flat : Sections.IsFlat u (totalConnection P H θ θbar a.conjugate)) :
    IsHiggsSection P u (RealConnection.quotientDbar P H) θ := by
  have hu : (sectionLift H u).IsFlat H₀ := (Sections.isFlat_iff _ _).mp flat
  exact sectionLift_higgs u H θ (a.lift_flat_higgs ωS hS hp hclosed (sectionLift H u) hu)

end StableOperators
end NonlinearBKNMorphism.Graphs.Hamiltonian
