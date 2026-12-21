import NonlinearBKNMorphism.Geometry.Coverings.HolomorphicCoverAtlas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open TopologicalSpace NonlinearHodge.PaperGeometry
open scoped unitInterval

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
universe u

/-- A path-connected covering of a second countable space has countable
fibres. Lift the entire family of paths with fixed endpoints at once. -/
theorem countableFiber {B D : Type*} [TopologicalSpace B] [SecondCountableTopology B]
    [TopologicalSpace D] [PathConnectedSpace D] {π : D → B} (hπ : IsCoveringMap π)
    (s : B) : Countable (π ⁻¹' {s}) := by
  obtain ⟨d⟩ := (PathConnectedSpace.nonempty : Nonempty D)
  let A : Set C(I, B) := {γ | γ 0 = π d ∧ γ 1 = s}
  let H : C(I × A, B) := ⟨fun p => p.2.val p.1, by fun_prop⟩
  let f := ContinuousMap.const A d
  have h0 : ∀ γ : A, H (0,γ) = π (f γ) := fun γ => γ.property.1
  let L := hπ.liftHomotopy H f h0
  have lift (t : I) (γ : A) : π (L (t,γ)) = γ.val t :=
    congrFun (hπ.liftHomotopy_lifts H f h0) (t,γ)
  let endpoint : A → π ⁻¹' {s} := fun γ => ⟨L (1,γ),(lift 1 γ).trans γ.property.2⟩
  have hc : Continuous endpoint :=
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hs : Function.Surjective endpoint := by
    intro e
    let δ := PathConnectedSpace.somePath d e.val
    let γ : A := ⟨⟨π ∘ δ,hπ.continuous.comp δ.continuous⟩,
      congrArg π δ.source,(congrArg π δ.target).trans e.property⟩
    have he : (fun t : I => L (t,γ)) = δ := hπ.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) δ.continuous
      (funext fun t => lift t γ) 0 ((hπ.liftHomotopy_zero H f h0 γ).trans δ.source.symm)
    exact ⟨γ,Subtype.ext ((congrFun he 1).trans δ.target)⟩
  let _ : DiscreteTopology (π ⁻¹' {s}) := (hπ s).1
  exact separableSpace_iff_countable.mp (hs.denseRange.separableSpace hc)

/-- Topological properties of the lifted source of the harmonic map. -/
theorem topology {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D]
    [SimplyConnectedSpace D] {π : D → S.carrier} (hπ : IsCoveringMap π) :
    T2Space D ∧ LocallyCompactSpace D ∧ ConnectedSpace D ∧ SecondCountableTopology D := by
  let _ : ChartedSpace S.model D := Suspension.liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let _ : ProperSpace S.model := FiniteDimensional.proper ℂ S.model
  exact ⟨Suspension.covering_t2Space hπ, ChartedSpace.locallyCompactSpace S.model D,
    inferInstance, Suspension.covering_secondCountable hπ (countableFiber hπ)⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
