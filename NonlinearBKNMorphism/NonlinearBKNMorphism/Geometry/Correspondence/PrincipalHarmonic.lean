import NonlinearBKNMorphism.Geometry.Correspondence.CartanGauge
import NonlinearBKNMorphism.Geometry.Correspondence.PathGroupAction
import NonlinearBKNMorphism.Geometry.Correspondence.CompactConjugation
import NonlinearBKNMorphism.Geometry.Correspondence.ComplexCommutator
import NonlinearBKNMorphism.Geometry.Correspondence.LieHomBracket
import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalPluriharmonic

/-!
# Cartan reduction and the principal equations on the path suspension

The compact Lie algebra at each point is the conjugate by any frame
of the tangent space at the identity of the compact subgroup. Its
conjugation preserves the bracket and acts by minus one on the
displacement of the two real connections. Thus flatness of the dual
connection, commutation of the Higgs fields and pluriharmonicity on
complex lines suffice for the principal Higgs equations.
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

@[instance_reducible] private def harmonicGaugeQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance harmonicGaugeAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  harmonicGaugeQuotient _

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

/-- The principal conditions on the displacement α in any of the
flat frames. The dual connection is d + 2α and its curvature contributes
the factor 2 in the second condition. -/
def PrincipalHarmonic (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, s ∈ (fun b => Axes.origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (Axes.path L x)) →
      let α := R.flatForm h c hc x (E := E)
      (∀ a, DifferentiableAt ℝ (fun t => α t a) s) ∧
      (∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
        (2 : ℕ) • commutator G (α s a) (α s b) = 0) ∧
      (∀ a b, commutator G (higgs α a s) (higgs α b s) = 0) ∧
      (∀ a, delta false (higgs α a) s a + commutator G (anti α a s) (higgs α a s) = 0)

theorem principal_higgs
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : CompactConjugation (LinearMap.range (D Z E ((stabilizer L form).subtype) 1).toLinearMap))
    (hh : R.PrincipalHarmonic h c hc E) : R.PrincipalHiggs h c hc E := by
  intro x s hs
  let g := (sliceFrame L form H x s).g
  let j := (stabilizer L form).subtype
  have hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ j := hH
  have hr' := hr.transport (complexAdjoint E g) (complexAdjoint_bijective g)
  rw [← conjugate_range j hj g] at hr'
  let α := R.flatForm h c hc x (E := E)
  have hfix (a : B) : hr'.conjugation (α s a) = -(α s a) := by
    let b := R.generator h c hc (sliceFrame L form H x s)
      (axisMap (K := K) ((bundleP).f x) (endpoint (slicePath L x s)) a)
    let u := compactAdjoint (form := form) g b (E := E)
    have hu : hr'.conjugation u = u := hr'.fixed ⟨b,rfl⟩
    change hr'.conjugation (-(Complex.I • u)) = - (-(Complex.I • u))
    rw [map_neg,map_smulₛₗ,Complex.conj_I,hu,neg_smul,neg_neg]
  have hbr : IsBilinearMap ℂ (commutator G (L := E)) := commutator_bilinear
  have hsub := map_range_closed ((conjugate g).comp j) ((conjugate_smooth (E := E) g).comp hj)
  obtain ⟨hd,hm,hk,hp⟩ := hh x s hs
  exact PrincipalEquations.At.of_pluriharmonic hbr hd hr'.conjugation hfix
    (hr'.bracket hbr hsub) hm hk hp

/-- Nonlinear splitting of the suspension from a principal reduction.
Smoothness of the action follows from holomorphic matrix coordinates. -/
def splittingOfHarmonic
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : CompactConjugation (LinearMap.range (D Z E ((stabilizer L form).subtype) 1).toLinearMap))
    (hh : R.PrincipalHarmonic h c hc E) : Splitting.{u,u} L := by
  letI := smoothGroupAction L hcoord
  letI := smoothSubgroupAction L hcoord (stabilizer L form) hH
  exact R.splittingOfPrincipal h c hc (hH.mdifferentiable (by simp) _)
    (inverseOrbitHol L hcoord) (R.principal_higgs h c hc hH hr hh)

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
