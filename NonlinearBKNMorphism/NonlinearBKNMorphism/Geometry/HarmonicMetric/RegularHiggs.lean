import NonlinearBKNMorphism.Geometry.HarmonicMetric.HiggsUnitary

/-!
# Vertical holomorphicity in the unitary Higgs atlas

For fixed base coordinate the change to a moving frame is complex affine
on the fiber. Thus a smooth choice of orthonormal frame preserves the
holomorphicity needed for the vertical derivative of the Higgs field.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

namespace MovingChart

/-- Holomorphicity on the whole vertical slice of the centered chart. -/
theorem higgs_fiber (O : Centered.Operators P) (C : BaseCover (dolbeaultJ P O.D))
    (hC : C.toCover.Smooth) (i : X) (u : SmoothSection B E P.f)
    (hθ : (realHiggs P O.θ).Integrable C.toCover)
    (F : Gauge (base (C.adapted hC i) u).target E) {t : B} {z : E}
    (hp : (t,z) ∈ (centered (C.adapted hC i) u F).total.target) (v : B) :
    DifferentiableAt ℂ (fiber (((centered (C.adapted hC i) u F).data O).T v) t) z := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let A := C.adapted hC i
  let σ := (product A).localGraph u
  let k := fun y : E => F.backward σ (t,y)
  have ht : t ∈ (base A u).target := hp.1
  have hk : k z ∈ A.total.target := hp.2
  have dk : DifferentiableAt ℂ k z := by
    let L := (F.map t).symm.toLinearMap.toContinuousLinearMap
    exact (differentiableAt_const t).prodMk
      (L.differentiableAt.add_const (σ t))
  let R := (F.map t).toLinearMap.toContinuousLinearMap
  have hw := holomorphic O C hC i hθ (p := k z) hk v
  refine (R.differentiableAt.comp z (hw.comp z dk)).congr_of_eventuallyEq ?_
  filter_upwards [dk.continuousAt.eventually (A.total.open_target.eventually_mem hk)] with y hy
  have he := higgs_eq O C hC i u F (p := k y) hy ht v
  have e : F.forward σ (k y) = (t,y) := F.forward_backward σ (t,y)
  change ((centered A u F).data O).T v (F.forward σ (k y)) = _ at he
  rw [e] at he
  exact he

end MovingChart

/-- A single unitary atlas with the nonlinear Higgs equations and
complex differentiability of the fiber coefficients along the section. -/
theorem unitary_higgs_regular (O : Centered.Operators P) (g : FiberwiseKahlerMetric P)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    (T : Cover (dolbeaultJ P O.D).endomorphism G) (hT : T.Smooth)
    (hθ : (realHiggs P O.θ).Integrable T) (u : SmoothSection B E P.f) :
    ∃ F : CenteredCover P u X, (∀ i, (F.chart i).Unitary g) ∧
      (∀ i s, s ∈ (F.chart i).base.source →
        HiggsAt ((F.chart i).horizontal O false) ((F.chart i).data O).T ((F.chart i).base s)) ∧
      ∀ i t, t ∈ (F.chart i).base.target → ∀ v,
        DifferentiableAt ℂ (fiber (((F.chart i).data O).T v) t) 0 := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  obtain ⟨C,hC⟩ := baseCover_exists T
  let a := C.adapted (hC hT)
  choose H hH using fun i => MovingChart.exists_unitary (a i) u g
  let F : CenteredCover P u X :=
    { chart := fun i => MovingChart.centered (a i) u (H i)
      cover := fun s => ⟨u.map s,MovingChart.base_mem (a _) u (C.mem _)⟩ }
  have hθ' := hθ.changeCover C.toCover
  refine ⟨F,hH,fun i => MovingChart.higgsAt O C (hC hT) i u hθ' (H i),?_⟩
  intro i t ht v
  obtain ⟨s,hs,rfl⟩ := (F.chart i).base.surjOn ht
  exact MovingChart.higgs_fiber O C (hC hT) i u hθ' (H i) ((F.chart i).target hs) v

end NonlinearBKNMorphism.HarmonicMetric
