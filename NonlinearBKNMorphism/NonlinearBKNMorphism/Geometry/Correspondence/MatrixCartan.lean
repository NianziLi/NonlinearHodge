import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalHarmonic
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixRealForm
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothGauge

/-!
# Principal equations in a smooth matrix presentation

Recover the compact real Lie algebra and the regularity of the local
one-form from the original geometric data. The reduced equations no
longer require any infinitesimal faithfulness or regularity hypothesis.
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

@[instance_reducible] private def matrixCartanQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance matrixCartanAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  matrixCartanQuotient _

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

omit [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [FiniteDimensional ℝ Z]
    [Nonempty L.Y.carrier] in
/-- A smooth injective homomorphism into affine matrix coordinates
has injective derivative by the left translation formula. -/
theorem matrix_injective
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord) :
    Function.Injective (D E (Slot L.G.n → ℂ) L.G.coord 1) := by
  apply injective_of_translates L.G.coord_injective
    ((real_smooth hcoord).mdifferentiable (by simp))
  intro g
  let T := L.G.ambientMul (L.G.coord g)
  exact ⟨T,((T.restrictScalars ℝ).differentiable.mdifferentiable _),fun k =>
    (L.G.ambientMul_coord g k).symm⟩

omit [Nonempty L.Y.carrier]
    [IsTopologicalGroup (stabilizer L form)] [MeasurableSpace (stabilizer L form)]
    [BorelSpace (stabilizer L form)] [ContinuousSMul (stabilizer L form) L.Y.carrier] in
theorem compact_conjugation
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form)) :
    CompactConjugation (LinearMap.range (D Z E (stabilizer L form).subtype 1).toLinearMap) := by
  rw [← sameStabilizer L form] at hr
  have hi : Function.Injective (D Z E (stabilizer L form).subtype 1) := by
    apply injective_mfderiv_one (stabilizer L form).subtype Subtype.val_injective
      (hH.mdifferentiable (by simp))
    intro k
    have hl : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : G => k.val * y) :=
      contMDiff_const.mul contMDiff_id
    exact hl.mdifferentiable (by simp) _
  exact CompactConjugation.of_compact_real_form hcoord hH (matrix_injective hcoord) hi hr

/-- Flatness of the dual principal connection d + 2α. -/
def DualFlat (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, s ∈ (fun b => Axes.origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (Axes.path L x)) →
      let α := R.flatForm h c hc x (E := E)
      ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
        (2 : ℕ) • commutator G (α s a) (α s b) = 0

/-- The two equations imposed on a pluriharmonic reduction in a flat
trivialization, commutation and harmonicity on each complex line. -/
def Pluriharmonic (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, s ∈ (fun b => Axes.origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (Axes.path L x)) →
      let α := R.flatForm h c hc x (E := E)
      (∀ a b, commutator G (higgs α a s) (higgs α b s) = 0) ∧
      (∀ a, delta false (higgs α a) s a + commutator G (anti α a s) (higgs α a s) = 0)

def splittingOfMatrix
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hm : R.DualFlat h c hc E)
    (hp : R.Pluriharmonic h c hc E) : Splitting.{u,u} L := by
  have hk := compact_conjugation hcoord hH hr
  apply R.splittingOfHarmonic h c hc hcoord hH hk
  intro x s hs
  refine ⟨?_,hm x s hs,hp x s hs⟩
  let _ := smoothGroupAction L hcoord
  let _ := smoothSubgroupAction L hcoord (stabilizer L form) hH
  have he := R.in_flat_frame h c hc (hH.mdifferentiable (by simp) _) (inverseOrbitHol L hcoord) x
  exact fun a => (smooth_in_flat_frame L H₀ x he s hs a).differentiableAt (by simp)

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
