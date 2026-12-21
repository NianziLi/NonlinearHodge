import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianStability
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedRelativeAll

/-!
# Normal energy criteria with separate hypotheses

The combined degree only uses stability of the Hamiltonian domain
and a Hermitian form on the compact source. The anomaly criterion
uses a parallel comoment and no closed extension on the total space.
The lift case includes ramified projections.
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

local instance subDegBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance subDegBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance subDegBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance subDegMeasV : MeasurableSpace V := borel V
local instance subDegMeasY : MeasurableSpace Y := borel Y
local instance subDegBorelV : BorelSpace V := ⟨rfl⟩
local instance subDegBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

open SmoothMorphism Transgression

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

set_option maxHeartbeats 900000


variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
  [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]

local instance subDegD : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance subDegT : IsManifold 𝓘(ℝ,D) ∞ T := realBaseSmooth D T
local instance subDegB : MeasurableSpace B := borel B
local instance subDegS : MeasurableSpace S := borel S
local instance subDegBB : BorelSpace B := ⟨rfl⟩
local instance subDegBS : BorelSpace S := ⟨rfl⟩

variable [PreconnectedSpace Y]
    (ωT : Subfibrations.TwoForm D T)
    (hT : Subfibrations.Hermitian (baseComplex D T) ωT)

local notation "θ₀" => realHiggs P θ
local notation "n₀" => Module.finrank ℂ D
local notation "fr₀" => unitaryFrame ωT hT

namespace StableOperators

variable (a : StableOperators g H θ θbar m) {ζ : Subfibrations.TwoForm B S}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω)
    (hζ : BaseCorrection (P := P) H m Ω ζ)

local notation "H₀" => shiftedHorizontal P H θ θbar a.conjugate

include ind ho hζ in
/-- Theorem 5.27, including the zero-dimensional case. -/
theorem immersed_degree (F : ImmersedFamily (inducedJ P H) D T) :
    let δ := F.exteriorDegree θ₀ H₀ (verticalModel g) Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0) ∧ (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  by_cases hn : 0 < n₀
  case neg =>
    have h := Nat.eq_zero_of_not_pos hn
    dsimp only
    rw [F.exterior_empty h]
    exact ⟨fun _ => rfl,fun _ => ⟨le_rfl,fun _ => rfl,fun _ => (F.empty h θ₀ H₀).1⟩⟩
  let c := a.degree
  let p := factors c.presentation a.conjugate Ω ζ ((a.corrected_iff ζ).mpr hζ)
    (verticalModel g) ind c.flat c.higgs
  let b := Module.finBasis ℝ D
  let G := baseMetric ωT hT
  let _ := G.locallyFinite b n₀
  let _ := G.openPos b n₀
  have hu := unitaryFrame_spec ωT hT
  have r := bundle_continuousData P H θ θbar a.conjugate (continuousForm_of_smooth ho)
  dsimp only
  rw [F.exteriorDegree_eq θ₀ H₀ (verticalModel g) Ω ζ ωT hT hn fr₀ hu, wedgeVolume_eq_metric hT]
  exact (F.degree_criterion_of_continuous p fr₀ r G hu (G.volume b n₀) hn).2

include ind ho hζ in
/-- No rank condition on the holomorphic projection is needed. -/
theorem lift_degree (F : HolomorphicLift (inducedJ P H) D T) :
    let δ := F.exteriorDegree Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0) ∧ (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  by_cases hn : 0 < n₀
  · exact F.exterior_inequality a.degree.presentation a.conjugate
      ((a.corrected_iff ζ).mpr hζ) ind a.degree.flat a.degree.higgs ho ωT hT hn
  have h := Nat.eq_zero_of_not_pos hn
  dsimp only
  rw [F.exterior_empty h]
  exact ⟨fun _ => rfl,fun _ => ⟨le_rfl,fun _ => rfl,fun _ => (F.empty h θ₀ H₀).1⟩⟩

end StableOperators

namespace ParallelOperators
variable [T2Space T] (a : ParallelOperators g H θ θbar m)
    (hd : ClosedPowerOn ωT (Module.finrank ℂ D - 1))

local notation "H₀" => shiftedHorizontal P H θ θbar a.conjugate

include hd in
/-- Theorem 5.34 for any compact semi-Kähler source. -/
theorem immersed_anomaly (F : ImmersedFamily (inducedJ P H) D T)
    (flat : F.IsFlat H₀) :
    let j := F.jet θ₀ H₀ (verticalModel g)
    let C := Frame.sampled (fun x => RelativeJet.op (j x)) fr₀
    F.IsHiggs θ₀ ↔ (∫ x, Frame.anomaly C (fun x => RelativeJet.tangent (j x)) x
      ∂wedgeVolume ωT hT) = 0 := by
  by_cases hn : 0 < n₀
  · let c := a.unified
    exact F.anomaly_of_power c.presentation a.conjugate c.flat c.higgs
      (verticalModel g) (connectionTwo_induces g H) ωT hT hn hd c.action.toFiberAction
      (c.vertical.canonical H) c.parallel (connectionTwo_smooth g H) flat
  have h := Nat.eq_zero_of_not_pos hn
  let _ : IsEmpty (Fin n₀) := by rw [h]; infer_instance
  exact ⟨fun _ => by simp [Frame.anomaly],fun _ => (F.empty h θ₀ H₀).2⟩

include hd hT in
/-- With zero relative tangent the anomaly vanishes identically. -/
theorem lift_flat_higgs (F : HolomorphicLift (inducedJ P H) D T)
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  by_cases hn : 0 < n₀
  · let c := a.unified
    exact F.flat_to_higgs_of_power c.presentation a.conjugate (connectionTwo_induces g H)
      c.flat c.higgs (connectionTwo_smooth g H) (c.vertical.canonical H) c.parallel ωT hT hn hd
      c.action.toFiberAction flat
  exact (F.empty (Nat.eq_zero_of_not_pos hn) θ₀ H₀).2

end ParallelOperators

end NonlinearBKNMorphism.Graphs.Hamiltonian
