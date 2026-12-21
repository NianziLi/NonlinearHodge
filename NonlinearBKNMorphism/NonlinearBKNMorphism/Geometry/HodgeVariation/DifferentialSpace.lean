import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedCurveIsomorphismRigidity
import Mathlib.Analysis.Complex.HasPrimitives

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Coefficients of global holomorphic one-forms, measured in the distinguished
coordinate at each point. Values of a chart coefficient outside its domain
play no role. -/
def holomorphicDifferentials (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Submodule ℂ (X → ℂ) where
  carrier := {f | ∃ ω, IsHolomorphicDifferential ω ∧ ∀ x, ω x x = f x}
  zero_mem' := by
    refine ⟨fun _ _ => 0, ⟨fun _ _ _ => analyticAt_const, ?_⟩, fun _ => rfl⟩
    intros
    exact zero_mul _
  add_mem' := by
    rintro f k ⟨α,ha,hf⟩ ⟨β,hb,hk⟩
    refine ⟨_, differentialLinearCombination ha hb 1 1, ?_⟩
    intro x
    simp [hf,hk]
  smul_mem' := by
    rintro c f ⟨α,ha,hf⟩
    refine ⟨_, differentialLinearCombination ha ha c 0, ?_⟩
    intro x
    simp [hf]

namespace DifferentialPeriod

omit [ChartedSpace ℂ X] in
theorem rank_periods {g : ℕ} (hg : HasGenus X g) (x : X) :
    FiniteDimensional ℝ ↥(realPeriodSpace x) ∧
      Module.finrank ℝ ↥(realPeriodSpace x) = 2 * g := by
  obtain ⟨v,hv,hu⟩ := hg.2 x
  let w : Fin (2 * g) → ↥(realPeriodSpace x) := fun i => ⟨v i,hv i⟩
  let A : (Fin (2 * g) → ℝ) →ₗ[ℝ] ↥(realPeriodSpace x) :=
    ∑ i, (LinearMap.proj i).smulRight (w i)
  have ev (a : Fin (2 * g) → ℝ) (p : Path x x) : (A a).val p = ∑ i, a i * v i p := by
    simp [A,w,LinearMap.sum_apply,Finset.sum_apply]
  have hin : Function.Injective A := by
    intro a b e
    apply (hu _ (A a).property).unique (ev a)
    intro p
    rw [e, ev]
  have hs : Function.Surjective A := by
    intro y
    obtain ⟨a,ha,-⟩ := hu _ y.property
    exact ⟨a,Subtype.ext (funext fun p => (ev a p).trans (ha p).symm)⟩
  refine ⟨FiniteDimensional.of_surjective A hs, ?_⟩
  rw [← (LinearEquiv.ofBijective A ⟨hin,hs⟩).finrank_eq]
  simp

theorem realized_kernel [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : ComplexAtlas X) (x : X) :
    ∃ d : ↥(realPeriodSpace x) →ₗ[ℝ] ℝ, ∀ χ, d χ = 0 → ∃ ω, Realizes ω χ.val := by
  obtain ⟨n,a,hcov,hpr,hov,han,hbig⟩ := orderedUnitCover h
  obtain ⟨H,hH⟩ := PeriodAtlas.diskPotentials x a hcov hbig
  obtain ⟨d,hd⟩ := PeriodDisk.harmonicCorrections a han hcov hpr hov H hH
  refine ⟨d,?_⟩
  intro χ hχ
  obtain ⟨V,hV,u,hu⟩ := hd χ hχ
  exact (hV.addSingleValued u).realizes h hu

end DifferentialPeriod
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
