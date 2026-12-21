import NonlinearBKNMorphism.Geometry.HarmonicMetric.PotentialPatches

/-!
# Real ddᶜ lemma in an arbitrary Hermitian tangent model

Rechart the same manifold with the model ℂⁿ to use the analytic
result on measurable patches. The resulting potential is intrinsic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential
open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

section Rechart

variable {n : ℕ} (Y) (b : Coord n ≃L[ℂ] E)

local notation "V" => Coord n
local notation "J" => 𝓘(ℂ,E)
local notation "I" => 𝓘(ℂ,V)

@[instance_reducible] private def charts : ChartedSpace V Y where
  atlas := (fun e : OpenPartialHomeomorph Y E => e.trans
    b.symm.toHomeomorph.toOpenPartialHomeomorph) '' atlas E Y
  chartAt y := (chartAt E y).trans b.symm.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source y := ⟨mem_chart_source E y,Set.mem_univ _⟩
  chart_mem_atlas y := ⟨chartAt E y,chart_mem_atlas E y,rfl⟩

private theorem compatible [IsManifold J ∞ Y] :
    let _ := charts Y b
    IsManifold I ∞ Y := by
  let _ := charts Y b
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩
  have hs := (StructureGroupoid.compatible (contDiffGroupoid ∞ J) he hf).1
  apply (b.symm.contDiff.comp_contDiffOn ((show ContDiffOn ℂ ∞
    (f ∘ e.symm) _ from hs).comp b.contDiff.contDiffOn ?_))
  rintro x ⟨hx,_⟩
  exact ⟨⟨hx.1.2,hx.2.1⟩,mem_range_self (b x)⟩

private theorem forward :
    let _ := charts Y b
    MDifferentiable J I (Equiv.refl Y).symm := by
  intro hcharts y
  apply (mdifferentiableAt_iff _ _).mpr
  refine ⟨show ContinuousAt (id : Y → Y) y from continuousAt_id,?_⟩
  rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ]
  have he := (chartAt E y).open_target.mem_nhds (mem_chart_target E y)
  apply b.symm.differentiableAt.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact congrArg b.symm ((chartAt E y).right_inv hz)

private theorem back :
    let _ := charts Y b
    MDifferentiable I J (Equiv.refl Y) := by
  intro hcharts y
  apply (mdifferentiableAt_iff _ _).mpr
  refine ⟨show ContinuousAt (id : Y → Y) y from continuousAt_id,?_⟩
  rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ]
  let e := chartAt E y
  have he : ∀ᶠ z in 𝓝 (b.symm (e y)), b z ∈ e.target := by
    apply b.continuous.continuousAt.eventually
    rw [b.apply_symm_apply]
    exact e.open_target.eventually_mem (mem_chart_target E y)
  apply b.differentiableAt.congr_of_eventuallyEq
  filter_upwards [he] with z hz using e.right_inv hz

end Rechart

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y] [T2Space Y] [CompactSpace Y]

/-- A compact Kähler manifold admits a real smooth potential for
every exact real form of type (1,1). -/
theorem exact_two_ddc (Ω : TwoForm E Y)
    (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω) (hc : ClosedTwo Ω)
    {α : TwoForm E Y} (hex : ExactTwo α) (ht : TypeEleven (baseComplex E Y) α) :
    ∃ u : Y → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧
      ∀ y a b, val (Subfibrations.ddc E u) y ![a,b] = 2 * val α y ![a,b] := by
  let n := Module.finrank ℂ E
  let b : Coord n ≃L[ℂ] E := (Module.finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  let _ := complexAtlasSmooth E Y
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ := charts Y b
  let _ := compatible Y b
  exact potential_on_equiv (n := n) (Equiv.refl Y) (back Y b) (forward Y b)
    Ω hΩ hc hex ht

end NonlinearBKNMorphism.Polarized.Potential

