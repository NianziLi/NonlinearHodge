import ComplexFiberBundle.Geometry.Mabuchi.CartanVelocityPotential
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {P : LieChart J E}


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {a : AlbaneseMap n Y V T}
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives



open MeasureTheory InducedOrbit PotentialConnection
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

open private realDdc realPotential from ComplexFiberBundle.Geometry.Mabuchi.HamiltonianImaginaryFlowGeodesic

variable [ConnectedSpace Y] [T2Space J] [ConnectedSpace J]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    (W : HolAction P n Y) (ho : Kahler om) (hr : RealizesHamiltonians W om)
    (R : P.RealForm (W.stabilizer om)) (M : MomentMap W om)

include ho in
theorem translatedAxisRate (D : P.Exponential) (g : J) (ξ : P.lie (W.stabilizer om)) :
    let X := P.axisMap (W.stabilizer om) ξ
    let σ := cartanPath (W.stabilizer om) D g X
    Velocity (formOrbit W om ∘ σ) (ddc (M.potential R X ∘ (W.back g).e)) := by
  intro X σ
  have h := pull_potential_velocity (W.back g) _ _ (M.orbit_velocity R ho (D.tangent X))
  intro c z hz v w
  apply (h c z hz v w).congr_of_eventuallyEq
  filter_upwards with t
  change formOrbit W om (project _ (g * D.exp (t • X))) c z v w =
    pull (W.back g) (W.orbit om (D.exp (t • X))) c z v w
  rw [formOrbit_project,W.orbit_mul]

include ho hr R M in
/-- Every centered real potential with holomorphic gradient occurs as
the prescribed initial value of a parallel velocity, along a single
translated imaginary exponential. -/
theorem parallelVelocityWithInitial (D : P.Exponential) (g : J)
    (he : Kahler (W.orbit om g)) (u : Scalar n Y)
    (hu : (∫ y, u.val y ∂volumeOf (W.orbit om g)) = 0)
    (hgrad : ∀ p : Patch n Y, ContDiffOn ℂ ∞ ((poissonGrad he u).val p) p.dom) :
    ∃ ξ : P.lie (W.stabilizer om),
      let σ := cartanPath (W.stabilizer om) D g (P.axisMap (W.stabilizer om) ξ)
      ∃ v, ParallelVelocity (formOrbit W om ∘ σ) v ∧ v 0 = u.val := by
  obtain ⟨ξ,hξ⟩ := halfMomentVelocity W ho hr R M g he u hu hgrad
  let X := P.axisMap (W.stabilizer om) ξ
  let σ := cartanPath (W.stabilizer om) D g X
  let f := M.potential R X ∘ (W.back g).e
  have hf : SmoothPotential (n := n) f :=
    ⟨(M.potential_smooth R X).1.comp (W.back g).e.continuous,
     fun c => (M.potential_smooth R X).2 (move (W.back g) c)⟩
  have hhalf : realPotential f 0 = u.val := by
    rw [hξ]
    funext y
    rw [realPotential,sub_zero]
    rfl
  obtain ⟨I⟩ := induced_exists ho R M
  obtain ⟨_,v,hv⟩ := translated_geodesics ho M I D g ξ
  have h0 : (formOrbit W om ∘ σ) 0 = W.orbit om g := by
    change formOrbit W om (project _ (g * D.exp ((0 : ℝ) • X))) = _
    have hD : D.exp ((0 : ℝ) • X) = 1 := (D.tangent X).start
    rw [hD,mul_one,formOrbit_project]
  have hv₀ : (∫ y, v 0 y ∂volumeOf (W.orbit om g)) = 0 := by
    rw [← h0]
    exact (hv.2.1 0).2
  refine ⟨ξ,v,hv,normalizedPotential_unique he _ _ (hv.2.1 0).1
    ⟨u.property.1,fun c z hz => (u.property.2 c z hz).contDiffWithinAt⟩ hv₀ hu ?_⟩
  intro c z hz a b
  have hd := (hv.2.2.1 0 c z hz a b).unique (translatedAxisRate W ho R M D g ξ c z hz a b)
  have hd' := realDdc hf 0 c z hz a b
  rw [hhalf] at hd'
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (hd.trans hd')

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
