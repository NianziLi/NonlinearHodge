import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianExactness
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneCurvature
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitContraction

/-!
# Changing the invariant curvature

On a compact reference fiber the moment equation for the given Kähler
metric forces the contraction of any invariant smooth closed two-form
to be exact. The form may depend on the chosen one-parameter group.
-/

noncomputable section

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Suspension.PathCover
open Filter Set
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold
open NonlinearBKNMorphism.ProjectiveMonodromy

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

@[instance_reducible] private def polarQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance polarAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  polarQuotient _

local notation "M" => (Slot L.G.n → ℂ)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "K₀" => stabilizer L form

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    (R : ReductionData L form H eqv (Z := Z))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [IsManifold 𝓘(ℂ,E) 1 L.G.Points]


variable [CompactSpace L.Y.carrier]


open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open NonlinearBKNMorphism

include R in
theorem invariant_moment (h : SuspendedMetric.Kahler L.Y form)
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val)
    (Ω : Subfibrations.TwoForm V Y) (hs : Subfibrations.SmoothTwo Ω)
    (hc : Subfibrations.ClosedTwo Ω)
    (hi : ∀ (t : ℝ) (y : Y) (u w : V),
      val Ω (flow L v t y) ![D V V (flow L v t) y u,D V V (flow L v t) y w] =
        val Ω y ![u,w]) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ g ∧
      ∀ y (w : V), D V ℝ g y w = val Ω y ![field L v y (chartAt V y y),w] := by
  obtain ⟨g,hg,he⟩ := R.exact_of_fixed (E := E) h hr hcoord hH v hv
    (contraction_closed L v Ω hs hc hi) (contraction_zero L v Ω)
  exact ⟨g,hg,fun y w => (DFunLike.congr_fun (he y) w).trans (contraction_apply L v Ω y w)⟩

include R in
theorem invariant_polarization (h : SuspendedMetric.Kahler L.Y form)
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    {I : Type} [Fintype I] (c : Coordinates L.Y I)
    (hinv : ∀ v : L.G.Lie, L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val →
      ∃ ρ Ω, HyperplaneCurvature L c ρ Ω ∧ ∀ (t : ℝ) (y : Y) (u w : V),
        val Ω (flow L v t y) ![D V V (flow L v t) y u,D V V (flow L v t) y w] =
          val Ω y ![u,w]) :
    PolarizedHamiltonian L c K₀ := by
  intro v hv
  rw [sameStabilizer L form] at hv
  obtain ⟨ρ,Ω,m,hi⟩ := hinv v hv
  obtain ⟨g,hg,he⟩ := R.invariant_moment (E := E) h hr hcoord hH v hv Ω m.smooth m.closed hi
  exact ⟨ρ,g,m.hamiltonian hg he⟩

end ReductionData

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
