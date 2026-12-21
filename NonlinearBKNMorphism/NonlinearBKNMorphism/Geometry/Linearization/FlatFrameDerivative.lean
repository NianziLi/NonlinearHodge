import NonlinearBKNMorphism.Geometry.HarmonicMetric.SmoothBundle

/-!
The sign of the original flat connection is the negative choice of the
Higgs field in the harmonic atlas. The frame-change identity below is
for arbitrary differentiable sections of the actual vector bundle.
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

section Matrix
variable [CompleteSpace E]

/-- Connection matrix for the original horizontal lift. -/
def flatMatrix (i : ι) : EndForm B E := fun v t =>
  (A.data i).chern v t - (A.data i).higgs v t -
    ContinuousLinearMap.adjoint ((A.data i).higgs v t)

private theorem flatMatrix_eq (i : ι) (v t : B) :
    A.flatMatrix i v t =
      (A.data i).chern v t + (A.data i).chern v t - (A.data i).associated v t := by
  unfold flatMatrix Chart.associated
  abel

theorem flatMatrix_change (h : A.LinearHarmonic)
    (hi : s ∈ (A.baseChart i).source) (hj : s ∈ (A.baseChart j).source)
    (v : B) (a : E) :
    derivEnd (jet (A.change i j)) v (A.baseChart i s) a +
      A.flatMatrix j (fderiv ℂ (A.transition i j) (A.baseChart i s) v)
        (A.baseChart j s) (A.verticalBundle.coordChange i j s a) =
      A.verticalBundle.coordChange i j s (A.flatMatrix i v (A.baseChart i s) a) := by
  rw [flatMatrix_eq,flatMatrix_eq]
  simp only [sub_apply, add_apply, map_sub, map_add]
  rw [← h.chern i j s hi hj v a, ← h.flat i j s hi hj v a]
  abel

end Matrix

/-- Coefficients of a section in a local trivialization, as a function
of the local base coordinate. -/
def coefficients (σ : ∀ x, A.verticalBundle.Fiber x) (i : ι) (t : B) : E :=
  let x := (A.baseChart i).symm t
  (A.verticalBundle.localTriv i ⟨x,σ x⟩).2

def SectionDiffAt (σ : ∀ x, A.verticalBundle.Fiber x) (s : S) : Prop :=
  ∀ i, s ∈ (A.baseChart i).source →
    DifferentiableAt ℝ (A.coefficients σ i) (A.baseChart i s)

variable (σ : ∀ x, A.verticalBundle.Fiber x)

theorem coefficients_at (hi : s ∈ (A.baseChart i).source) :
    A.coefficients σ i (A.baseChart i s) =
      A.verticalBundle.coordChange (A.indexAt s) i s (σ s) := by
  unfold coefficients
  dsimp only
  rw [(A.baseChart i).left_inv hi]
  rfl

theorem coefficients_change (hi : s ∈ (A.baseChart i).source)
    (hj : s ∈ (A.baseChart j).source) :
    A.coefficients σ j (A.baseChart j s) =
      A.verticalBundle.coordChange i j s (A.coefficients σ i (A.baseChart i s)) := by
  rw [A.coefficients_at σ hi,A.coefficients_at σ hj]
  exact (A.verticalBundle.coordChange_comp _ _ _ s ⟨⟨A.covers s,hi⟩,hj⟩ (σ s)).symm

variable [ChartedSpace B S] (hA : A.Smooth)

include hA in
theorem frame_derivative (hi : s ∈ (A.baseChart i).source)
    (hj : s ∈ (A.baseChart j).source) (hσ : A.SectionDiffAt σ s) (v : B) :
    fderiv ℝ (A.coefficients σ j) (A.baseChart j s)
        (fderiv ℂ (A.transition i j) (A.baseChart i s) v) =
      A.verticalBundle.coordChange i j s (fderiv ℝ (A.coefficients σ i) (A.baseChart i s) v) +
      derivEnd (jet (A.change i j)) v (A.baseChart i s)
        (A.coefficients σ i (A.baseChart i s)) := by
  let F (t : B) := (jet (A.change i j) t).restrictScalars ℝ
  let t := A.baseChart i s
  let W := A.coefficients σ i
  have near : ∀ᶠ z in 𝓝 t, z ∈ (A.baseChart i).target ∧
      (A.baseChart i).symm z ∈ (A.baseChart j).source := by
    have ht := (A.baseChart i).map_source hi
    have e : (A.baseChart i).symm t ∈ (A.baseChart j).source := by
      rwa [show (A.baseChart i).symm t = s from (A.baseChart i).left_inv hi]
    exact ((A.baseChart i).open_target.eventually_mem ht).and
      (((A.baseChart i).symm.continuousAt ht).eventually ((A.baseChart j).open_source.eventually_mem e))
  have reg : ∀ᶠ z in 𝓝 t, Regular (A.change i j) z := by
    filter_upwards [near] with z hz
    have r := (A.overlap i j _ ((A.baseChart i).map_target hz.1) hz.2).regular
    rwa [(A.baseChart i).right_inv hz.1] at r
  have eq : A.coefficients σ j ∘ A.transition i j =ᶠ[𝓝 t] fun z => F z (W z) := by
    filter_upwards [near] with z hz
    have e := A.coefficients_change σ ((A.baseChart i).map_target hz.1) hz.2
    change A.coefficients σ j ((A.baseChart j) ((A.baseChart i).symm z)) =
      F ((A.baseChart i) ((A.baseChart i).symm z)) (W ((A.baseChart i) ((A.baseChart i).symm z))) at e
    rw [(A.baseChart i).right_inv hz.1] at e
    exact e
  have hF : DifferentiableAt ℝ F t :=
    (jet_smooth reg (hA.change i j s hi hj)).differentiableAt (by simp)
  have ht : DifferentiableAt ℂ (A.transition i j) t := (A.overlap i j s hi hj).baseHol
  have hj' : DifferentiableAt ℝ (A.coefficients σ j) (A.transition i j t) := by
    rw [A.transition_at hi]
    exact hσ _ hj
  have e := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp t hj' (ht.restrictScalars ℝ),
    (ht.hasFDerivAt.restrictScalars ℝ).fderiv, fderiv_clm_apply hF (hσ i hi),
    A.transition_at hi] at e
  have ec := fderiv_clm_apply hF (differentiableAt_const (W t))
  rw [fderiv_const_apply, ContinuousLinearMap.comp_zero,zero_add] at ec
  rw [← ec] at e
  exact DFunLike.congr_fun e v

end NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas
