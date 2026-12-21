import NonlinearBKNMorphism.Examples.Subfibrations.HiggsKazdanWarner
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsDeterminant
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsAscoli
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsEllipticLimit

/-!
# Example 4.22 with geometric degrees

The nonzero degree of the first line supplies the integral obstruction
used in both scalar solvers. The existence, uniqueness up to positive
scale, orthogonality and failure of flatness follow on the compact
Riemann surface.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Complex InnerProductSpace Laplacian Bochner MetricTensor Coupling.Global MeasureTheory Arrow
open scoped Topology Manifold ContDiff ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    {E : Bundle S ι}

theorem Density.compactLimit {Q : ι → ℂ → ℝ} (hQ : E.Density Q) : E.CompactLimit Q := by
  intro u f hb he hf
  exact compact_limit E Q (fun i z hz => (hQ.smooth i z hz).continuousAt)
    u f (fun n => (he n).1) hb (fun n => (he n).2) hf

namespace Centers

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S]
    (c : E.Centers) (Ω : Subfibrations.TwoForm ℂ S)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)
    (h : E.Split) (u : E.Arrow) {a b : ι → ℂ → ℂ}

theorem kazdanWarner {k : Fin 2} (hk : LineMetric E k a) (hd : c.degree h hk Ω hΩ ≠ 0) :
    c.KazdanWarner Ω hΩ :=
  c.kazdanWarner_of_limits Ω hΩ h hk hd (fun ho => elliptic_limit ho)
    (fun _ hQ => hQ.compactLimit)

variable (ha : LineMetric E 0 a) (hb : LineMetric E 1 b)
local notation "d₁" => c.degree h ha Ω hΩ
local notation "d₂" => c.degree h hb Ω hΩ
local notation "dE" => c.totalDegree h ha hb Ω hΩ

theorem harmonic_degree_criterion (hu : u.Nonzero) :
    (∃ H, E.Harmonic u.θ H) ↔ dE = 0 ∧ d₁ < d₂ := by
  rw [totalDegree_eq]
  constructor
  · rintro ⟨H,hH⟩
    exact c.necessary_degrees u h Ω hΩ hu ha hb hH
  · rintro ⟨hz,hd⟩
    have he : d₁ ≠ 0 := by linarith
    exact (c.harmonic_iff_degrees Ω hΩ h u ha hb
      (c.poisson Ω hΩ h ha he) (c.kazdanWarner Ω hΩ h ha he) hu).mpr ⟨hz,hd⟩

/-- The slope test uses the unique invariant line and the sum of the
two geometric Chern degrees. The line equations use the actual adjoint
of the Higgs field in the harmonic metric. -/
theorem example_422 (hu : u.Nonzero) (h₀ : dE = 0) (hd : d₁ < d₂) :
    E.Higgs u.θ ∧ E.Line E.first ∧ E.Invariant u.θ E.first ∧
    (∀ L, E.Line L → E.Invariant u.θ L → L = E.first ∧ 2 * d₁ < dE) ∧
    ∃ H A P, E.Metric H ∧ E.Equations u.θ H A P ∧
      (∀ K, E.Harmonic u.θ K → E.Proportional H K) ∧
      LineMetric E 0 (summand H 0) ∧ LineMetric E 1 (summand H 1) ∧
      (∀ i z, z ∈ (E.e i).target →
        H i z = orthogonalSum (summand H 0) (summand H 1) i z ∧
        curvature (summand H 0 i) z + u.φ i z * u.adj H i z = 0 ∧
        curvature (summand H 1 i) z - u.adj H i z * u.φ i z = 0) ∧
      ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first := by
  rw [totalDegree_eq] at h₀ ⊢
  have he : d₁ ≠ 0 := by linarith
  obtain ⟨ht,hl,hi,hs,H,A,P,hm,heq,hn,hdiag,hscalar,hflat⟩ :=
    c.example_of_degrees Ω hΩ h u ha hb (c.poisson Ω hΩ h ha he)
      (c.kazdanWarner Ω hΩ h ha he) hu h₀ hd
  refine ⟨ht,hl,hi,hs,H,A,P,hm,heq,hn,hscalar.first,hscalar.second,?_,hflat⟩
  intro i z hz
  refine ⟨?_,scalar_equations hm hdiag heq hz⟩
  obtain ⟨h₁,h₂⟩ := hdiag i z hz
  ext p q
  fin_cases p <;> fin_cases q <;> simp [orthogonalSum,summand,h₁,h₂]

end Centers
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
