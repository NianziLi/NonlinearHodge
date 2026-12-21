import NonlinearBKNMorphism.Geometry.Coupling.ParametricPrimitive
import NonlinearBKNMorphism.Geometry.Coupling.NormalizedPrimitive
import NonlinearBKNMorphism.Geometry.Coupling.FiberParameterIntegral

/-!
# Smooth families of normalized primitives

On a compact fiber, smooth densities with respect to a fixed finite
measure give smooth averages. The normalizing constant is recovered by
averaging the anchored primitive. This avoids imposing any parameter
regularity on the original choice of fiberwise primitives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open MeasureTheory Set
open scoped Manifold ContDiff

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace Y] [MeasurableSpace Y]

/-- A smooth family on one parameter chart. The density condition is
expressed on continuous test functions, so it applies directly to
volume ratios for Riemannian metrics. -/
structure SmoothMeasureFamily (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V Y] (U : Set B) (μ : B → Measure Y) : Prop where
  finite : ∀ s ∈ U, IsFiniteMeasure (μ s)
  nonzero : ∀ s ∈ U, μ s ≠ 0
  density : ∃ (ν : Measure Y) (ρ : B → Y → ℝ), IsFiniteMeasure ν ∧
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ ρ.uncurry (U ×ˢ univ) ∧
      ∀ s ∈ U, ∀ f : Y → ℝ, Continuous f →
        (∫ y, f y ∂μ s) = ∫ y, ρ s y * f y ∂ν

namespace SmoothMeasureFamily

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V Y] {U : Set B} {μ : B → Measure Y}

theorem const (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    (U : Set B) (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν] :
    SmoothMeasureFamily V U (fun _ => ν) := by
  refine ⟨fun _ _ => inferInstance, fun _ _ => NeZero.ne ν,
    ν, fun _ _ => 1, inferInstance, contMDiffOn_const, ?_⟩
  intro s hs f _
  simp only [one_mul]

variable [IsManifold 𝓘(ℝ,V) ∞ Y] [OpensMeasurableSpace Y] [CompactSpace Y] [T2Space Y]
    (hμ : SmoothMeasureFamily V U μ) (ho : IsOpen U) {F : B → Y → ℝ}

include hμ ho

theorem integral (hs : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ F.uncurry (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun s => ∫ y, F s y ∂μ s) U := by
  obtain ⟨ν, ρ, hν, hρ, he⟩ := hμ.density
  let G := fun s y => ρ s y * F s y
  have hm : ContMDiff 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × ℝ => p.1 * p.2) :=
    contMDiff_iff_contDiff.mpr (contDiff_fst.mul contDiff_snd)
  have hg : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ G.uncurry (U ×ˢ univ) :=
    hm.comp_contMDiffOn (hρ.prodMk_space hs)
  apply (contDiffOn_fiberIntegral ν ho hg).congr
  intro s hu
  exact he s hu _ (continuousOn_univ.mp (hs.continuousOn.uncurry_left s hu))

theorem mass : ContDiffOn ℝ ∞ (fun s => (μ s).real univ) U := by
  have h := hμ.integral (F := fun _ _ => 1) ho contMDiffOn_const
  simpa only [integral_const, smul_eq_mul, mul_one] using h

theorem average (hs : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ F.uncurry (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun s => ⨍ y, F s y ∂μ s) U := by
  have hn (s : B) (hu : s ∈ U) : (μ s).real univ ≠ 0 := by
    let : IsFiniteMeasure (μ s) := hμ.finite s hu
    let : NeZero (μ s) := ⟨hμ.nonzero s hu⟩
    exact measureReal_univ_ne_zero
  apply (((hμ.mass ho).inv hn).mul (hμ.integral ho hs)).congr
  intro s _
  exact average_eq _ _

variable [PreconnectedSpace Y]
    (hd : ∀ s ∈ U, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (F s))
    (hs : SmoothVerticalDerivative V U F)

include hd hs

/-- Normalize any choice of primitives, even if the chosen constants
are discontinuous in the parameter. -/
theorem normalize :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
      (fun p : B × Y => normalizePrimitive (μ p.1) (F p.1) p.2) (U ×ˢ univ) := by
  by_cases h : Nonempty Y
  · obtain ⟨y₀⟩ := h
    let G := fun s y => F s y - F s y₀
    have hg : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ G.uncurry (U ×ˢ univ) :=
      parametric_primitive ho F hd hs y₀
    have ha := contMDiffOn_iff_contDiffOn.mpr (hμ.average ho hg)
    have hb : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
        (fun p : B × Y => ⨍ y, G p.1 y ∂μ p.1) (U ×ˢ univ) :=
      ha.comp contMDiff_fst.contMDiffOn (fun _ hp => hp.1)
    apply (hg.sub hb).congr
    rintro ⟨s,y⟩ ⟨hu,_⟩
    let : IsFiniteMeasure (μ s) := hμ.finite s hu
    let : NeZero (μ s) := ⟨hμ.nonzero s hu⟩
    have hi : Integrable (F s) (μ s) :=
      (hd s hu).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : (⨍ z, G s z ∂μ s) = (⨍ z, F s z ∂μ s) - F s y₀ := by
      exact (average_sub hi (integrable_const (F s y₀))).trans (by rw [average_const])
    change F s y - (⨍ z, F s z ∂μ s) =
      (F s y - F s y₀) - (⨍ z, G s z ∂μ s)
    rw [he]
    abel
  · intro p _
    exact (h ⟨p.2⟩).elim

/-- Fiberwise differentiability, a smooth vertical differential and
zero mean imply joint smoothness of the family. -/
theorem primitive (hz : ∀ s ∈ U, ∫ y, F s y ∂μ s = 0) :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ F.uncurry (U ×ˢ univ) := by
  apply (hμ.normalize ho hd hs).congr
  rintro ⟨s,y⟩ ⟨hu,_⟩
  change F s y = normalizePrimitive (μ s) (F s) y
  rw [normalizePrimitive, average_eq, hz s hu, smul_zero, sub_zero]

omit hd hs in
/-- A family of normalized primitives is smooth as soon as the prescribed
one-forms are smooth in fiber coordinates. -/
theorem normalized {η : B → Y → V →L[ℝ] ℝ}
    (hn : ∀ s ∈ U, IsNormalizedPrimitive (μ s) (η s) (F s))
    (hη : ∀ y : Y, ContDiffOn ℝ ∞ (fun p : B × V =>
      (η p.1 ((chartAt V y).symm p.2)).comp
        (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V y).symm p.2))
          (U ×ˢ (chartAt V y).target)) :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ F.uncurry (U ×ˢ univ) := by
  refine hμ.primitive ho (fun s hu => (hn s hu).differentiable) ?_
    (fun s hu => (hn s hu).zero)
  intro y
  apply (hη y).congr
  rintro ⟨s,z⟩ ⟨hu,hz⟩
  let e := chartAt V y
  have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.symm z :=
    (mdifferentiable_chart _).symm.mdifferentiableAt hz
  have h := mfderiv_comp z ((hn s hu).differentiable (e.symm z)) he
  rw [mfderiv_eq_fderiv, (hn s hu).differential] at h
  exact h

end SmoothMeasureFamily
end NonlinearBKNMorphism.Coupling
