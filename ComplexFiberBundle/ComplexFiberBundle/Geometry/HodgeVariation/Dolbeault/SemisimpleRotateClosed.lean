import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleFixedPullback

/-! # Closedness after rotation by a constant complex structure

In complex coordinates for one member of a quaternionic triple, the other
two fundamental forms are related by insertion of the fixed complex
structure into either slot. The cyclic identity for one implies it for
the other.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeSymplectic

set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 5

/-- Inserting a constant complex structure in a closed form preserves
closedness whenever insertion in the two slots agrees locally. -/
theorem rotate_closed {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (J : U →L[ℝ] U) {Ω Ω' : U → Form U} {x : U}
    (hJ : ∀ v, J (J v) = -v) (smooth : ContDiffAt ℝ ∞ Ω x)
    (closed : ∀ a b c, exterior Ω x a b c = 0)
    (rot : ∀ᶠ y in 𝓝 x, ∀ v w, Ω' y v w = Ω y (J v) w)
    (anti : ∀ᶠ y in 𝓝 x, ∀ v w, Ω y (J v) w = Ω y v (J w)) :
    ContDiffAt ℝ ∞ Ω' x ∧ ∀ a b c, exterior Ω' x a b c = 0 := by
  let L : Form U →L[ℝ] Form U := (ContinuousLinearMap.compL ℝ U U (U →L[ℝ] ℝ)).flip J
  let R : Form U →L[ℝ] Form U :=
    ContinuousLinearMap.compL ℝ U (U →L[ℝ] ℝ) (U →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ U U ℝ).flip J)
  have left : Ω' =ᶠ[𝓝 x] L ∘ Ω := by
    filter_upwards [rot] with y hy
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext (hy v)
  have right : Ω' =ᶠ[𝓝 x] R ∘ Ω := by
    filter_upwards [rot, anti] with y hr ha
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => (hr v w).trans (ha v w)
  refine ⟨(L.contDiff.contDiffAt.comp x smooth).congr_of_eventuallyEq left, ?_⟩
  have hΩ : HasFDerivAt Ω (fderiv ℝ Ω x) x :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := Ω) (x := x) (smooth.differentiableAt (by simp))
  have diff (T : Form U →L[ℝ] Form U) (he : Ω' =ᶠ[𝓝 x] T ∘ Ω) :
      fderiv ℝ Ω' x = T.comp (fderiv ℝ Ω x) :=
    by
      have dt : HasFDerivAt (T ∘ Ω) (T.comp (fderiv ℝ Ω x)) x :=
        HasFDerivAt.comp (𝕜 := ℝ) (f := Ω) (g := T) x T.hasFDerivAt hΩ
      have hrot : HasFDerivAt Ω' (T.comp (fderiv ℝ Ω x)) x :=
        HasFDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (f := T ∘ Ω) (f₁ := Ω') dt he
      exact HasFDerivAt.fderiv (𝕜 := ℝ) (f := Ω') (x := x) hrot
  have dl (u v w : U) :
      fderiv ℝ Ω' x u v w = fderiv ℝ Ω x u (J v) w := by
    rw [diff L left]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
  have dr (u v w : U) :
      fderiv ℝ Ω' x u v w = fderiv ℝ Ω x u v (J w) := by
    rw [diff R right]
    simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
  have both (u v w : U) :
      fderiv ℝ Ω x u (J v) (J w) = -fderiv ℝ Ω x u v w := by
    rw [← dl, dr, hJ, map_neg]
  have one (u v w : U) :
      fderiv ℝ Ω x (J u) v w + fderiv ℝ Ω' x v w u + fderiv ℝ Ω' x w u v = 0 := by
    rw [dr v w u, dl w u v]
    exact closed (J u) v w
  intro a b c
  have three := closed (J a) (J b) (J c)
  rw [exterior, both, both, both] at three
  unfold exterior
  linarith only [one a b c, one b c a, one c a b, three]

end NonlinearHodge.PaperGeometry.RelativeSymplectic
