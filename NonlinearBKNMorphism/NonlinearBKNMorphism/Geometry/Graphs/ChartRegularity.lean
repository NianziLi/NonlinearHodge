import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Geometry.Linearization.SmoothSplittings

/-!
# Regularity of the complex charts of a sub-fibration

The real smoothness needed for pullback connections is only imposed on
the forward coordinate maps of the ambient complex atlas. It passes to
the projected atlas by composition. Inverse coordinates are smooth by
the inverse function theorem at each point of the chart.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates

variable {D A E G X Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace A Z]
  {J : X → D →ₗ[ℝ] D} {K : Z → A →ₗ[ℝ] A}

/-- Compatibility of the forward complex coordinates with the real
smooth manifold underlying the fiber bundle. -/
def Cover.Smooth (C : Cover J E) : Prop :=
  ∀ x, ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (C.atPoint x).e (C.atPoint x).e.source

/-- The projected atlas of Proposition 6.8(i) inherits smoothness from
the ambient atlas. -/
theorem Projected.smooth {T : Cover K G} [IsScalarTower ℝ ℂ G] {f : X → Z}
    (C : Projected J T f) (hT : T.Smooth) (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ f) :
    C.toCover.Smooth := by
  intro x
  refine ContMDiffOn.congr ?_ (C.coord x)
  have hp : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,Model D) ∞ (C.p x) :=
    contMDiff_iff_contDiff.mpr (C.p x |>.restrictScalars ℝ).contDiff
  exact hp.comp_contMDiffOn ((hT _).comp hf.contMDiffOn (C.into x))

/-- The inverse of a C¹ real chart with smooth forward coordinates
is smooth on its entire target, also when the real models differ. -/
theorem Chart.smooth_symm [FiniteDimensional ℝ D] (c : Chart J E)
    (hc : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ c.e c.e.source) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ c.e.symm c.e.target := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  let x := c.e.symm y
  have hx := c.e.map_target hy
  let a := chartAt D x
  have ha : x ∈ a.source := mem_chart_source D x
  let e := a.symm.trans c.e
  have he : y ∈ e.target := ⟨hy,ha⟩
  have hd : Function.Bijective (realD D E c.e x) := by
    refine ⟨(c.left hx).injective, fun v => ?_⟩
    exact ⟨_,c.right hy v⟩
  let L := (LinearEquiv.ofBijective (realD D E c.e x).toLinearMap hd).toContinuousLinearEquiv
  have h := hc.contMDiffAt (c.e.open_source.mem_nhds hx)
  have hw : ContDiffWithinAt ℝ ∞ e (Set.range (id : D → D)) (e.symm y) :=
    (contMDiffAt_iff.mp h).2
  rw [Set.range_id, contDiffWithinAt_univ] at hw
  have hL : fderiv ℝ e (e.symm y) = L.toContinuousLinearMap := by
    change _ = realD D E c.e x
    unfold realD mfderiv
    rw [ite_eq_left (h.mdifferentiableAt (by simp))]
    change _ = fderivWithin ℝ e (Set.range (id : D → D)) (e.symm y)
    rw [Set.range_id,fderivWithin_univ]
  have h' : HasFDerivAt e L.toContinuousLinearMap (e.symm y) :=
    hL ▸ (hw.differentiableAt (by simp)).hasFDerivAt
  have hs := e.contDiffAt_symm he h' hw
  exact (contMDiffAt_iff.mpr ⟨c.e.symm.continuousAt hy,hs.contDiffWithinAt⟩)

/-- Holomorphic transition functions of the base have all derivatives. -/
theorem complexBaseSmooth (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (S : Type*) [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] : IsManifold 𝓘(ℂ,B) ∞ S := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,B)) he he').1
  have o : IsOpen (𝓘(ℂ,B).symm ⁻¹' (e.symm.trans e').source ∩ Set.range 𝓘(ℂ,B)) := by
    simpa using (e.symm.trans e').open_source
  let _ := FiniteDimensional.completeSpace ℂ B
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd o
    (h.differentiableOn one_ne_zero)).contDiffOn o.uniqueDiffOn

/-- The complex differential of a base chart is invertible on its source. -/
theorem base_regular {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] {s t : S} (ht : t ∈ (chartAt B s).source) :
    Function.Bijective (NzLean.DifferentialGeometry.Bundle214.baseD (chartAt B s) t) := by
  let c := chartAt B s
  have he : c.symm ∘ c =ᶠ[𝓝 t] id := by
    filter_upwards [c.open_source.eventually_mem ht] with z hz using c.left_inv hz
  have h := he.mfderiv_eq (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,B))
  have hf : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) c t :=
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) c.symm (c t) :=
    (contMDiffOn_chart_symm.contMDiffAt
      (c.open_target.mem_nhds (c.map_source ht))).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t hg hf, mfderiv_id] at h
  let L := NzLean.DifferentialGeometry.Bundle214.baseD c t
  have hi : Function.Injective L := by
    have le : Function.LeftInverse (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) c.symm (c t)) L :=
      fun b => DFunLike.congr_fun h b
    exact le.injective
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := L)).mp hi⟩

end NonlinearBKNMorphism.Graphs.ComplexCoordinates
