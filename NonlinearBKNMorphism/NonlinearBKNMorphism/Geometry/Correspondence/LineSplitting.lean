import NonlinearBKNMorphism.Geometry.Correspondence.CartanDense
import NonlinearBKNMorphism.Geometry.Correspondence.LineHarmonic

/-!
# The real harmonic equation on the principal reduction

In the original flat coordinates the trace on each complex line
is the ordinary real trace of the derivative of the displacement.
The Maurer–Cartan identity cancels the second component of the mixed
equation. The second input is commutation of the Higgs directions.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def lineSplittingQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance lineSplittingAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  lineSplittingQuotient _

set_option maxHeartbeats 1200000

open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)

variable (c : Chart.Cover R.associated)

local notation "H₀" => R.connection h c

local notation "D₀" => realConnection L

open GeometricData Axes

open PrincipalEquations LocalField
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle

variable (hc : R.CartanCharts h c)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]

variable [SigmaCompactSpace L.G.Points]

/-- The real trace equations on complex lines together with
commutation of the holomorphic components. -/
def LineEquations (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, s ∈ (fun b => Axes.origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (Axes.path L x)) →
      let α := R.flatForm h c hc x (E := E)
      (∀ a b, commutator G (higgs α a s) (higgs α b s) = 0) ∧
      (∀ a, fderiv ℝ (fun t => α t a) s a +
        fderiv ℝ (fun t => α t (Complex.I • a)) s (Complex.I • a) = 0)

theorem pluriharmonic_iff_line
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form)) :
    R.Pluriharmonic h c hc E ↔ R.LineEquations h c hc E := by
  let _ := smoothGroupAction L hcoord
  let _ := smoothSubgroupAction L hcoord (stabilizer L form) hH
  have hm := R.dualFlat_of_cartan h c hc hcoord hH hr
  have hC : IsBilinearMap ℂ (commutator G (L := E)) := commutator_bilinear
  refine forall_congr' fun x => forall_congr' fun s => forall_congr' fun hs => and_congr_right' ?_
  have ha := R.in_flat_frame h c hc (hH.mdifferentiable (by simp) _) (inverseOrbitHol L hcoord) x
  exact pluriharmonic_iff_real hC
    (fun a => (smooth_in_flat_frame L H₀ x ha s hs a).differentiableAt (by simp)) (hm x s hs)

def splittingOfLines
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hp : R.LineEquations h c hc E) : Splitting.{u,u} L :=
  R.splittingOfCartan h c hc hcoord hH hr
    ((R.pluriharmonic_iff_line h c hc hcoord hH hr).mpr hp)

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
