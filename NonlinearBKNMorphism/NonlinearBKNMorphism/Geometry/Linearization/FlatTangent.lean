import NonlinearBKNMorphism.Geometry.HarmonicMetric.RelativeTangent
import NonlinearBKNMorphism.Geometry.Linearization.FlatFrameDerivative

/-!
A global covariant derivative on the pullback tangent bundle.
The chosen index and the chart used to read the derivative may differ.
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

variable [ChartedSpace B S]

local notation "IB" => 𝓘(ℝ,B)

def velocity (i : ι) (s : S) : B →L[ℝ] B := mfderiv IB IB (A.baseChart i) s

variable [CompleteSpace E] (hA : A.Smooth) (h : A.LinearHarmonic)

omit [CompleteSpace E] in
include hA in
theorem velocity_change (hi : s ∈ (A.baseChart i).source)
    (hj : s ∈ (A.baseChart j).source) (v : B) :
    A.velocity j s v =
      fderiv ℂ (A.transition i j) (A.baseChart i s) (A.velocity i s v) := by
  have h₁ := ((hA.base i).contMDiffAt
    ((A.baseChart i).open_source.mem_nhds hi)).mdifferentiableAt (by simp)
  have ht : DifferentiableAt ℂ (A.transition i j) (A.baseChart i s) :=
    (A.overlap i j s hi hj).baseHol
  have h₂ : MDifferentiableAt IB IB (A.transition i j) (A.baseChart i s) :=
    mdifferentiableAt_iff_differentiableAt.mpr (ht.restrictScalars ℝ)
  have eq : (A.baseChart j : S → B) =ᶠ[𝓝 s] A.transition i j ∘ (A.baseChart i) := by
    filter_upwards [(A.baseChart i).open_source.eventually_mem hi] with x hx
    exact (A.transition_at (j := j) hx).symm
  have e := eq.mfderiv_eq (I := IB) (I' := IB)
  rw [mfderiv_comp s h₂ h₁, mfderiv_eq_fderiv, (ht.hasFDerivAt.restrictScalars ℝ).fderiv] at e
  exact DFunLike.congr_fun e v

variable (σ : ∀ x, A.verticalBundle.Fiber x)

/-- The connection in a fixed local frame. -/
def frameCovariant (i : ι) (s : S) (v : B) : E :=
  fderiv ℝ (A.coefficients σ i) (A.baseChart i s) (A.velocity i s v) +
    A.flatMatrix i (A.velocity i s v) (A.baseChart i s) (A.coefficients σ i (A.baseChart i s))

include hA h in
theorem frameCovariant_change (hi : s ∈ (A.baseChart i).source)
    (hj : s ∈ (A.baseChart j).source) (hσ : A.SectionDiffAt σ s) (v : B) :
    A.frameCovariant σ j s v = A.verticalBundle.coordChange i j s (A.frameCovariant σ i s v) := by
  unfold frameCovariant
  rw [A.velocity_change hA hi hj, A.frame_derivative σ hA hi hj hσ,
    A.coefficients_change σ hi hj, add_assoc, A.flatMatrix_change h hi hj, map_add]

/-- The flat connection acts on the bundle, independently of a local
trivialization. -/
def covariant (s : S) (v : B) : A.verticalBundle.Fiber s :=
  A.frameCovariant σ (A.indexAt s) s v

include hA h in
theorem covariant_read (hi : s ∈ (A.baseChart i).source)
    (hσ : A.SectionDiffAt σ s) (v : B) :
    (A.verticalBundle.localTriv i ⟨s,A.covariant σ s v⟩).2 =
      A.frameCovariant σ i s v :=
  (A.frameCovariant_change hA h σ (A.covers s) hi hσ v).symm

end NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas
