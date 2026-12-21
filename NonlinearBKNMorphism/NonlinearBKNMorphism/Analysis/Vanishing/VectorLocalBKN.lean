import NonlinearBKNMorphism.Analysis.Vanishing.VectorLocalFrames
import NonlinearBKNMorphism.Analysis.Vanishing.VectorWindowVolume
import NonlinearBKNMorphism.Analysis.Vanishing.VectorSpecialization

/-!
# Linear BKN from arbitrary local frames

Intersect the chosen base charts with the frame domains. Both integral
identities use the positive measure and exterior degree of the original
base. The preferred charts need not trivialize the bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector.LocalFrames

open Bochner MeasureTheory MetricFrame
open scoped Manifold ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]
    (L : LocalFrames W V) (hs : L.Smooth E) (u : ∀ s, V s)

/-- The original two-form obtained by pulling back the potential in
the chart of a local frame at each point. -/
def pull : Subfibrations.TwoForm E S :=
  let F := L.metric hs
  letI := L.cover.charts E
  fun p => pulledPotential (canonical F) u p

variable (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]
    (h : L.Compatible E) (hu : L.Regular u E)

local notation "N" => Module.finrank ℂ E

include h hu in
/-- Both nonlinear and linear energy expressions use the original
Hermitian volume and the original exterior degree. -/
theorem specialization :
    let μ := wedgeVolume Ω hΩ
    let d := twoDegree Ω hΩ (L.pull hs u)
    let F := L.metric hs
    let Ω₁ := L.cover.form E Ω
    let H := L.cover.hermitian E hΩ
    let M := L.cover.manifold E
    letI := L.cover.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    let R := canonical F
    (∫ p, graphPrimeSq F u Ω₁ H p ∂μ) - (∫ p, graphBarSq F u Ω₁ H p ∂μ) +
      (∫ p, MetricFrame.horizontalTrace F u Ω₁ H p ∂μ) = N * d ∧
    (∫ p, primeSq R u Ω₁ H p ∂μ) - (∫ p, barSq R u Ω₁ H p ∂μ) =
      ((N : ℝ)/2) * d - (1/2 : ℝ) * (∫ p, curvaturePair R u Ω₁ H p ∂μ) := by
  let d := twoDegree Ω hΩ (L.pull hs u)
  have hm := L.cover.volume Ω hΩ
  have hd := L.cover.degree Ω hΩ (L.pull hs u)
  let F := L.metric hs
  let Ω₁ := L.cover.form E Ω
  have H := L.cover.hermitian E hΩ
  have M := L.cover.manifold E
  have hc := L.compatible hs h
  have hr := L.regular u hs hu
  let _ := L.cover.charts E
  let _ : IsManifold 𝓘(ℂ,E) 1 S := M
  change twoDegree Ω₁ H (pulledPotential (canonical F) u) = d at hd
  have hh := MetricFrame.specialization F u Ω₁ H hr hc
  rw [hm,hd] at hh
  exact hh

include h hu in
/-- Complex graded-commutator identity on zero-forms and the torsion
term as an exterior integral in the original atlas. -/
theorem bkn :
    let μ := wedgeVolume Ω hΩ
    let d := twoDegree Ω hΩ (L.pull hs u)
    let F := L.metric hs
    let Ω₁ := L.cover.form E Ω
    let H := L.cover.hermitian E hΩ
    let M := L.cover.manifold E
    letI := L.cover.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    let R := canonical F
    let t := ∫ p, inner ℂ (gradedTorsion R u Ω₁ H p) ((R p).unitary u (chartAt E p p)) ∂μ
    ((∫ p, barSq R u Ω₁ H p ∂μ : ℝ) : ℂ) =
      ((∫ p, primeSq R u Ω₁ H p ∂μ : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, curvaturePair R u Ω₁ H p ∂μ : ℝ) : ℂ) + t ∧
    t = -((N : ℂ)/2) * (d : ℂ) := by
  let d := twoDegree Ω hΩ (L.pull hs u)
  have hm := L.cover.volume Ω hΩ
  have hd := L.cover.degree Ω hΩ (L.pull hs u)
  let F := L.metric hs
  let Ω₁ := L.cover.form E Ω
  have H := L.cover.hermitian E hΩ
  have M := L.cover.manifold E
  have hc := L.compatible hs h
  have hr := L.regular u hs hu
  let _ := L.cover.charts E
  let _ : IsManifold 𝓘(ℂ,E) 1 S := M
  change twoDegree Ω₁ H (pulledPotential (canonical F) u) = d at hd
  have hh := MetricFrame.bkn F u Ω₁ H hc hr
  rw [hm,hd] at hh
  exact hh

end NonlinearBKNMorphism.Vanishing.Vector.LocalFrames
