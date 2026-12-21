import NonlinearBKNMorphism.Geometry.Linearization.FlatLeibniz
import NonlinearBKNMorphism.Geometry.Linearization.FlatMatrixCurvature

/-!
Intrinsic properties of the original flat connection on the bundle.
The coordinate used for the differential of a scalar in the Leibniz
rule is eliminated by the chain rule on the base.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas

variable {S ι B E : Type*} [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A : AdaptedAtlas S ι B E) {i j : ι} {s : S}

set_option maxHeartbeats 900000

variable [ChartedSpace B S] [CompleteSpace E]

local notation "IB" => 𝓘(ℝ,B)

/-- The three connection identities and the reading in each frame. -/
def CovariantLaws : Prop :=
  (∀ (σ : ∀ x, A.verticalBundle.Fiber x) s, IsLinearMap ℝ (A.covariant σ s)) ∧
  (∀ (σ τ : ∀ x, A.verticalBundle.Fiber x) s,
    A.SectionDiffAt σ s → A.SectionDiffAt τ s → ∀ v,
      A.covariant (σ + τ) s v = A.covariant σ s v + A.covariant τ s v) ∧
  (∀ (σ : ∀ x, A.verticalBundle.Fiber x) s (f : S → ℂ),
    A.SectionDiffAt σ s → MDifferentiableAt IB 𝓘(ℝ,ℂ) f s → ∀ v : B,
      A.covariant (fun x => f x • σ x) s v = f s • A.covariant σ s v +
        (show ℂ from mfderiv IB 𝓘(ℝ,ℂ) f s v) • σ s) ∧
  ∀ (σ : ∀ x, A.verticalBundle.Fiber x) i s, s ∈ (A.baseChart i).source →
    A.SectionDiffAt σ s → ∀ v,
      (A.verticalBundle.localTriv i ⟨s,A.covariant σ s v⟩).2 = A.frameCovariant σ i s v

theorem covariant_laws (hA : A.Smooth) (h : A.LinearHarmonic)
    (hi : ∀ i, ContMDiffOn IB IB ∞ (A.baseChart i).symm (A.baseChart i).target) :
    A.CovariantLaws := by
  refine ⟨fun σ => A.covariant_linear σ h, fun σ τ _ => A.covariant_add σ τ, ?_,
    fun σ _ _ hs => A.covariant_read hA h σ hs⟩
  intro σ s f hσ hf v
  let i := A.indexAt s
  have hx : s ∈ (A.baseChart i).source := A.covers s
  have hc := ((hA.base i).contMDiffAt
    ((A.baseChart i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := ((hi i).contMDiffAt
    ((A.baseChart i).open_target.mem_nhds ((A.baseChart i).map_source hx))).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt IB 𝓘(ℝ,ℂ) f ((A.baseChart i).symm (A.baseChart i s)) := by
    rwa [(A.baseChart i).left_inv hx]
  have hg := hf'.comp (A.baseChart i s) hd
  have eq : f =ᶠ[𝓝 s] (f ∘ (A.baseChart i).symm) ∘ (A.baseChart i) := by
    filter_upwards [(A.baseChart i).open_source.eventually_mem hx] with x hx'
    exact congrArg f ((A.baseChart i).left_inv hx').symm
  have de := eq.mfderiv_eq (I := IB) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_comp s hg hc, mfderiv_eq_fderiv] at de
  rw [de]
  exact A.covariant_smul σ f hσ (mdifferentiableAt_iff_differentiableAt.mp hg) v

end NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas
