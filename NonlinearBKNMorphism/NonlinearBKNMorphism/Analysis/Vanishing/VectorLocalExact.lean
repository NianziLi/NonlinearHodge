import NonlinearBKNMorphism.Analysis.Vanishing.VectorLocalBKN

/-!
# Exactness and the semi-Kähler specialization in the original atlas

The primitive constructed from the Chern current persists under the
restriction of the preferred charts. In particular the torsion pairing
vanishes on a semi-Kähler base for arbitrary local frames.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Bochner Coupling.Global MeasureTheory
open scoped Manifold ContDiff

variable {E S : Type*} [NormedAddCommGroup E] [TopologicalSpace S] [ChartedSpace E S]

namespace Windows

variable [NormedSpace ℂ E] (U : Windows S)

theorem one_same {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (η : S → E →L[ℝ] ℝ) (f : D → S) :
    let a := plotOne η f
    letI := U.charts E
    plotOne η f = a := by
  funext x
  exact congrArg ((η (f x)).comp) (U.deriv_same E f x)

theorem exact_iff (Ω : Subfibrations.TwoForm E S) :
    let a := ExactTwo Ω
    let Ω₁ := U.form E Ω
    letI := U.charts E
    ExactTwo Ω₁ ↔ a := by
  constructor
  · rintro ⟨η,hη⟩
    refine ⟨η,?_⟩
    intro n f s ho hf
    have h := hη f s ho ((U.smooth_iff E f s).mpr hf)
    rw [U.one_same η f,U.pull_same E Ω f] at h
    exact h
  rintro ⟨η,hη⟩
  refine ⟨η,?_⟩
  intro n f s ho hf
  rw [U.one_same η f,U.pull_same E Ω f]
  exact hη f s ho ((U.smooth_iff E f s).mp hf)

end Windows

namespace LocalFrames

variable {W : Type*} [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (L : LocalFrames W V) (hs : L.Smooth E) (u : ∀ s, V s)
    (h : L.Compatible E) (hu : L.Regular u E)

include h hu in
theorem pull_exact : ExactTwo (L.pull hs u) := by
  apply (L.cover.exact_iff (L.pull hs u)).mp
  let F := L.metric hs
  have M := L.cover.manifold E
  have hc := L.compatible hs h
  have hr := L.regular u hs hu
  let _ := L.cover.charts E
  let _ : IsManifold 𝓘(ℂ,E) 1 S := M
  exact pulled_exact (MetricFrame.canonical F) u (MetricFrame.Compatible.chern F hc) hr

variable (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

include h hu in
theorem torsion_zero (hd : ClosedPowerOn Ω (Module.finrank ℂ E - 1)) :
    let μ := wedgeVolume Ω hΩ
    let F := L.metric hs
    let Ω₁ := L.cover.form E Ω
    let H := L.cover.hermitian E hΩ
    let M := L.cover.manifold E
    letI := L.cover.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 S := M
    let R := MetricFrame.canonical F
    (∫ p, inner ℂ (gradedTorsion R u Ω₁ H p) ((R p).unitary u (chartAt E p p)) ∂μ) = 0 := by
  refine (L.bkn hs u Ω hΩ h hu).2.trans ?_
  by_cases hn : 0 < Module.finrank ℂ E
  · rw [twoDegree_exact Ω hΩ hn hd (L.pull_exact hs u h hu)]
    simp
  have hz : (Module.finrank ℂ E : ℂ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hn
  simp [hz]

end LocalFrames

end NonlinearBKNMorphism.Vanishing.Vector
