import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smoothness of the atlas and the projection in Lemma 5.3

In finite dimension the Cauchy estimate applied to the coordinate
expressions gives complex smoothness from complex differentiability.
Restriction of scalars gives the real smoothness used by the Levi form.
-/

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Topology Manifold ContDiff
namespace NonlinearBKNMorphism.Subfibrations

theorem complexAtlasSmooth (D T : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [TopologicalSpace T] [ChartedSpace D T]
    [IsManifold 𝓘(ℂ,D) 1 T] : IsManifold 𝓘(ℂ,D) ∞ T := by
  let _ := FiniteDimensional.completeSpace ℂ D
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,D)) he he').1
  have ho : IsOpen (𝓘(ℂ,D).symm ⁻¹' (e.symm.trans e').source ∩ range 𝓘(ℂ,D)) := by
    simpa using (e.symm.trans e').open_source
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (h.differentiableOn one_ne_zero)).contDiffOn ho.uniqueDiffOn

theorem realAtlasOfComplex (D T : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) ∞ T] :
    IsManifold 𝓘(ℝ,D) ∞ T := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  exact ContDiffOn.restrict_scalars ℝ
    (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,D)) he he').1

variable {D B T S : Type*} [NormedAddCommGroup D] [NormedAddCommGroup B]
    [NormedSpace ℂ D] [NormedSpace ℂ B] [TopologicalSpace T] [ChartedSpace D T]
    [TopologicalSpace S] [ChartedSpace B S] {g : T → S}

section Real

variable [NormedSpace ℝ D] [NormedSpace ℝ B]
    [IsScalarTower ℝ ℂ D] [IsScalarTower ℝ ℂ B] {n : ℕ∞ω}

theorem smoothAt_of_complex {x : T} (h : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,B) n g x) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) n g x := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp h
  exact contMDiffAt_iff.mpr ⟨hc,hd.restrict_scalars ℝ⟩

theorem smoothOn_of_complex {U : Set T} (ho : IsOpen U)
    (h : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,B) n g U) :
    ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,B) n g U :=
  fun _ hx => (smoothAt_of_complex (h.contMDiffAt (ho.mem_nhds hx))).contMDiffWithinAt

theorem smooth_of_complex (h : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,B) n g) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) n g :=
  fun _ => smoothAt_of_complex (h _)

end Real

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,D) 1 T] [IsManifold 𝓘(ℂ,B) 1 S]

theorem holomorphic_smoothOn {U : Set T} (ho : IsOpen U)
    (h : MDifferentiableOn 𝓘(ℂ,D) 𝓘(ℂ,B) g U) :
    ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ g U := by
  let _ := FiniteDimensional.completeSpace ℂ B
  intro x hx
  let a := chartAt D x
  let b := chartAt B (g x)
  let V := U ∩ g ⁻¹' b.source
  have hv : IsOpen V := h.continuousOn.isOpen_inter_preimage ho b.open_source
  let W := a.target ∩ a.symm ⁻¹' V
  have hw : IsOpen W := a.symm.isOpen_inter_preimage hv
  have hax : x ∈ a.source := mem_chart_source _ _
  have hwx : a x ∈ W := by
    refine ⟨a.map_source hax,?_⟩
    change a.symm (a x) ∈ V
    rw [a.left_inv hax]
    exact ⟨hx,mem_chart_source _ _⟩
  have hd : DifferentiableOn ℂ (b ∘ g ∘ a.symm) W := by
    intro z hz
    have ha : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) a.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,D)) x).symm.mdifferentiableAt hz.1
    have hb : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) b (g (a.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,B)) (g x)).mdifferentiableAt hz.2.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hb.comp z ((h.mdifferentiableAt (ho.mem_nhds hz.2.1)).comp z ha))).differentiableWithinAt
  have hsm : ContDiffAt ℂ ∞ (b ∘ g ∘ a.symm) (a x) :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd hw hd).contDiffOn
      hw.uniqueDiffOn).contDiffAt (hw.mem_nhds hwx)
  exact (contMDiffAt_iff.mpr ⟨(h.mdifferentiableAt (ho.mem_nhds hx)).continuousAt,
    hsm.contDiffWithinAt⟩).contMDiffWithinAt

theorem holomorphic_smooth (h : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) g) :
    ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ g :=
  contMDiffOn_univ.mp (holomorphic_smoothOn isOpen_univ h.mdifferentiableOn)

end NonlinearBKNMorphism.Subfibrations
