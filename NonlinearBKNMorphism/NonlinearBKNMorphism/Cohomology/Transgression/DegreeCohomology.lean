import NonlinearBKNMorphism.Cohomology.Transgression.ExactTransgression
import NonlinearBKNMorphism.Cohomology.Sections.PowerClass

/-!
# The transgressed degree and de Rham classes

The corrected forms, rather than their two separate summands, need to
be closed. A primitive of their difference on the source induces one
for the difference of the transgressions. Integration on a compact
semi-Kähler base then gives Lemma 5.31.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k l : ℕ}
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))

variable {α β : Subfibrations.TwoForm (B × V) X}
    {ζ η : Subfibrations.TwoForm B S}
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) (hβ : Subfibrations.SmoothTwo β)
    (hζ : Subfibrations.SmoothTwo ζ) (hη : Subfibrations.SmoothTwo η)
    (cα : Subfibrations.ClosedTwo (α - Subfibrations.pullTwo (B × V) f ζ))
    (cβ : Subfibrations.ClosedTwo (β - Subfibrations.pullTwo (B × V) f η))
    (he : ExactTwo ((α - Subfibrations.pullTwo (B × V) f ζ) -
      (β - Subfibrations.pullTwo (B × V) f η)))

include hn hf hα hβ hζ hη cα cβ he in
/-- Both the corrected de Rham class on the total space and the class
of the penultimate power on the base may be kept fixed. -/
theorem degree_same_classes {Ψ : Subfibrations.TwoForm B S}
    (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ)
    (hh : SamePowerClass Ω Ψ (Module.finrank ℂ B - 1)) :
    A.transgressedDegree hΩ α ζ = A.transgressedDegree hΨ β η := by
  have ha : Subfibrations.SmoothTwo (α - Subfibrations.pullTwo (B × V) f ζ) :=
    smooth_corrected_input hf hα hζ
  have hb : Subfibrations.SmoothTwo (β - Subfibrations.pullTwo (B × V) f η) :=
    smooth_corrected_input hf hβ hη
  unfold transgressedDegree
  rw [← A.raw_sub_pull hf hα hζ, ← A.raw_sub_pull hf hβ hη]
  exact twoDegree_cohomological hΩ hΨ (A.raw_smooth ha) (A.raw_closed hf ha cα) hn
    (A.raw_smooth hb) (A.raw_exact_sub hf ha cα hb cβ he) hh

include hn hd hf hα hβ hζ hη cα cβ he in
theorem degree_eq_of_exact_sub :
    A.transgressedDegree hΩ α ζ = A.transgressedDegree hΩ β η := by
  have ha : Subfibrations.SmoothTwo (α - Subfibrations.pullTwo (B × V) f ζ) :=
    smooth_corrected_input hf hα hζ
  have hb : Subfibrations.SmoothTwo (β - Subfibrations.pullTwo (B × V) f η) :=
    smooth_corrected_input hf hβ hη
  unfold transgressedDegree
  rw [← A.raw_sub_pull hf hα hζ, ← A.raw_sub_pull hf hβ hη]
  exact twoDegree_eq_of_exact_sub Ω hΩ hn hd (A.raw_smooth ha) (A.raw_smooth hb)
    (A.raw_exact_sub hf ha cα hb cβ he)

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z]
    {u : X → Z} {g : Z → S} {ω₁ ω₂ : Subfibrations.TwoForm W Z}
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u)
    (hg : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,B) ∞ g)

include hu hg

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [MeasurableSpace B]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S] in
theorem pull_corrected (ω₁ : Subfibrations.TwoForm W Z) (ζ : Subfibrations.TwoForm B S) :
    Subfibrations.pullTwo (B × V) u (ω₁ - Subfibrations.pullTwo W g ζ) =
      Subfibrations.pullTwo (B × V) u ω₁ - Subfibrations.pullTwo (B × V) (g ∘ u) ζ := by
  funext x
  unfold Subfibrations.pullTwo
  dsimp only [Pi.sub_apply]
  rw [mfderiv_comp x ((hg _).mdifferentiableAt (by simp)) ((hu _).mdifferentiableAt (by simp))]
  rfl

include hn hd hζ hη in
/-- Lemma 5.31 for a genuine map into the total space. The hypothesis
on the de Rham classes is imposed only after restriction by u. -/
theorem degree_of_pull_classes (A : FiberAtlas (g ∘ u) e O)
    (h₁ : Subfibrations.SmoothTwo ω₁) (h₂ : Subfibrations.SmoothTwo ω₂)
    (d₁ : Subfibrations.ClosedTwo (ω₁ - Subfibrations.pullTwo W g ζ))
    (d₂ : Subfibrations.ClosedTwo (ω₂ - Subfibrations.pullTwo W g η))
    (hc : ExactTwo (Subfibrations.pullTwo (B × V) u (ω₁ - Subfibrations.pullTwo W g ζ) -
      Subfibrations.pullTwo (B × V) u (ω₂ - Subfibrations.pullTwo W g η))) :
    A.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u ω₁) ζ =
    A.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u ω₂) η := by
  have ca : Subfibrations.ClosedTwo (Subfibrations.pullTwo (B × V) u
      (ω₁ - Subfibrations.pullTwo W g ζ)) := Subfibrations.ClosedTwo.pull hu d₁
  have cb : Subfibrations.ClosedTwo (Subfibrations.pullTwo (B × V) u
      (ω₂ - Subfibrations.pullTwo W g η)) := Subfibrations.ClosedTwo.pull hu d₂
  rw [pull_corrected hu hg] at ca cb
  rw [pull_corrected hu hg,pull_corrected hu hg] at hc
  exact A.degree_eq_of_exact_sub hΩ hn hd (hg.comp hu) (h₁.pull hu) (h₂.pull hu) hζ hη ca cb hc

end NonlinearBKNMorphism.Bochner.FiberAtlas

