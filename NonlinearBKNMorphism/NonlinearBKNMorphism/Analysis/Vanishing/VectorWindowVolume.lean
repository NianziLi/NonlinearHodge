import NonlinearBKNMorphism.Analysis.Vanishing.VectorWindows
import NonlinearBKNMorphism.Cohomology.Sections.PowerOrientation
import NonlinearBKNMorphism.Cohomology.Sections.TwoFormDegree

/-!
# The Hermitian integrals are unchanged by shrinking the atlas

The inverse derivative of every restricted chart agrees with the
original derivative. Thus both atlases give the same top-form density
on the smaller domains. Uniqueness identifies the measures, and the
exterior quotient gives the same degree in every dimension.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector.Windows

open Filter Topology Bochner MeasureTheory
open scoped Manifold ContDiff
open private image_measurable from NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S] (U : Windows S)
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

theorem vectors {n : ℕ} (b : Module.Basis (Fin (2*n)) ℝ E)
    (p s : S) (hs : s ∈ (U.chart E p).source) :
    let v := chartVectors b p s
    let M := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    chartVectors b p s = v := by
  have h := chartVectors_eq b p s hs.1
  have hD := U.deriv_same E (chartAt E p).symm (chartAt E p s)
  have hm := U.manifold E
  let _ := U.charts E
  let _ : IsManifold 𝓘(ℂ,E) 1 S := hm
  exact (chartVectors_eq b p s hs).trans ((congrArg (fun L : E →L[ℝ] E => L ∘ b) hD).trans h.symm)

theorem frame :
    let e := unitaryFrame Ω hΩ
    let Ω₁ := U.form E Ω
    let H := U.hermitian E hΩ
    let M := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    unitaryFrame Ω₁ H = e := by
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

theorem volume :
    let μ := wedgeVolume Ω hΩ
    let Ω₁ := U.form E Ω
    let H := U.hermitian E hΩ
    let M := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    wedgeVolume Ω₁ H = μ := by
  have hv := U.vectors (realReference E)
  have hμ := wedgeVolume_spec hΩ
  have him (p : S) (A : Set S) (ha : MeasurableSet A) (hs : A ⊆ (chartAt E p).source) :
      MeasurableSet ((chartAt E p) '' A) := image_measurable p ha hs
  let Ω₁ := U.form E Ω
  have H := U.hermitian E hΩ
  have M := U.manifold E
  let _ := U.charts E
  let _ : IsManifold 𝓘(ℂ,E) 1 S := M
  apply (unique_wedgeVolume H (unitaryFrame_spec Ω₁ H) (realReference E)).unique
    (wedgeVolume_spec H)
  intro p A ha hs
  refine (hμ p A ha (fun s h => (hs h).1)).trans ?_
  apply setLIntegral_congr_fun
  · exact him p A ha (fun _ h => (hs h).1)
  rintro y ⟨s,hs',rfl⟩
  dsimp only
  have ht := (chartAt E p).map_target ((chartAt E p).map_source (hs hs'))
  exact congrArg (fun v => ENNReal.ofReal |wedgeEval v
    (omegaTop Ω₁ (unitaryFrame Ω₁ H) ((chartAt E p).symm (chartAt E p s)))|) (hv p _ ht).symm

theorem degree (α : Subfibrations.TwoForm E S) :
    let d := twoDegree Ω hΩ α
    let Ω₁ := U.form E Ω
    let α₁ := U.form E α
    let H := U.hermitian E hΩ
    let M := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    twoDegree Ω₁ H α₁ = d := by
  have hu := U.frame Ω hΩ
  have hv (p : S) := U.vectors (realReference E) p p ⟨mem_chart_source E p, U.mem p⟩
  have hm := U.volume Ω hΩ
  dsimp only [twoDegree,wedgeDegree]
  rw [hm]
  apply integral_congr_ae
  filter_upwards with p
  rw [hu,hv]
  rfl

end NonlinearBKNMorphism.Vanishing.Vector.Windows
