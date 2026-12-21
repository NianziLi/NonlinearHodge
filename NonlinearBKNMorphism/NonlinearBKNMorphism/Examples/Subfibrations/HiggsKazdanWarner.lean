import NonlinearBKNMorphism.Examples.Subfibrations.HiggsWeightedMean
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsScalarIteration

/-!
# Kazdan–Warner from the shifted linear solver

The first step solves the Poisson equation with source F + βQ of
integral zero. The second step solves a scalar exponential equation
with weight Q. Their sum has the required curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers

open Complex InnerProductSpace Laplacian Bochner MetricTensor Coupling.Global MeasureTheory Arrow
open scoped Topology Manifold ContDiff ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (c : E.Centers) (Ω : Subfibrations.TwoForm ℂ S)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)
    (h : E.Split) {a : ι → ℂ → ℂ} {k : Fin 2} (ha : LineMetric E k a)

theorem kazdanWarner_of_limits (hd : c.degree h ha Ω hΩ ≠ 0)
    (hr : EllipticLimit) (hc : ∀ Q, E.Density Q → E.CompactLimit Q) :
    c.KazdanWarner Ω hΩ := by
  intro F Q hF hQ hi hn hq hq'
  have hp : E.PositiveWeight Q := ⟨hQ,hq,hq'⟩
  obtain ⟨β,hβ,v,hv,ev⟩ := c.correct_source Ω hΩ h ha hd hp hF hi hn
  obtain ⟨u,hu⟩ := hp.exponential hr (hc _ hQ) (c.weighted_poisson Ω hΩ h ha hd hp)
    v hv hβ
  refine ⟨(v : S → ℝ) + (u : S → ℝ),SmoothFunction.add hv hu.1,?_⟩
  intro i z hz
  rw [show ((v : S → ℝ) + (u : S → ℝ)) ∘ (E.e i).symm = v ∘ (E.e i).symm + u ∘ (E.e i).symm from rfl,
    ((hv i z hz).of_le (m := 2) (by simp)).laplacian_add ((hu.1 i z hz).of_le (by simp)),
    ev i z hz,hu.2 i z hz]
  change 2 * (F i z + β * Q i z) +
    2 * (Q i z * (2 * Real.exp (2 * (v ((E.e i).symm z) + u ((E.e i).symm z))) - β * 1)) =
    2 * F i z + 4 * Q i z * Real.exp (2 * (v ((E.e i).symm z) + u ((E.e i).symm z)))
  ring

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers
