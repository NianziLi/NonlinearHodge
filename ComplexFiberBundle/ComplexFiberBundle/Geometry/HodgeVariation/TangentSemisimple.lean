import ComplexFiberBundle.Geometry.HodgeVariation.AbelianIdeal
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointInChart
import ComplexFiberBundle.Algebra.LieGroups.SemisimpleFactorBridge

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups CartanConjugation

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℂ,E) ⊤ G]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem bracketJacobi (G : Type) [Group G] [TopologicalSpace G]
    [T2Space G] [SecondCountableTopology G] [ChartedSpace E G] [LieGroup 𝓘(ℂ,E) ⊤ G]
    (x y z : E) :
    groupBracket E G x (groupBracket E G y z) =
      groupBracket E G (groupBracket E G x y) z +
      groupBracket E G y (groupBracket E G x z) := by
  let M : ComplexManifold.{0} := .mk G E
  let : Group M.carrier := inferInstanceAs (Group G)
  let : LieGroup 𝓘(ℂ,M.model) ⊤ M.carrier := inferInstanceAs (LieGroup 𝓘(ℂ,E) ⊤ G)
  let L := GroupLieAlgebra 𝓘(ℂ,M.model) M.carrier
  let i : E → L := fun u => u
  let B : E → E → E := fun u v => (⁅i u, i v⁆ : L)
  have hb (u v : E) : groupBracket E G u v = B u v := canonicalBracket M (i u) (i v)
  simp_rw [hb]
  exact leibniz_lie (i x) (i y) (i z)

/-- A connected complex Lie group with no nontrivial connected abelian
normal subgroup has zero solvable radical in its tangent Lie algebra. -/
theorem tangentSemisimple (ss : SemisimpleGroup G) : Semisimple E G := by
  have : LieGroup 𝓘(ℂ,E) ∞ G := inferInstance
  obtain ⟨c,hd,hf,hl,_⟩ := generalExponentialChart E G
  have hb := bracketInChart c hd hf hl.self_of_nhds
  intro W hw h
  obtain ⟨n,hn⟩ := h
  have ideal (j : ℕ) : ∀ x y : E, y ∈ derivedSeries E G W j →
      c.ad x y ∈ derivedSeries E G W j := by
    induction j with
    | zero =>
      intro x y hy
      rw [← hb]
      exact hw x y hy
    | succ j ih =>
      let U := derivedSeries E G W j
      intro x y hy
      suffices h : derivedStep E G U ≤ Submodule.comap (c.ad x) (derivedStep E G U) from h hy
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,z,hz,rfl⟩
      change c.ad x (groupBracket E G y z) ∈ derivedStep E G U
      rw [← hb,bracketJacobi]
      apply Submodule.add_mem
      · exact Submodule.subset_span ⟨groupBracket E G x y,by rw [hb]; exact ih x y hy,z,hz,rfl⟩
      · exact Submodule.subset_span ⟨y,hy,groupBracket E G x z,by rw [hb]; exact ih x z hz,rfl⟩
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    apply abelianIdeal_zero c _ ss (ideal n)
    intro x y hx hy
    rw [← hb]
    have hm : groupBracket E G x y ∈ derivedSeries E G W (n+1) :=
      Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
    rwa [hn,Submodule.mem_bot] at hm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
