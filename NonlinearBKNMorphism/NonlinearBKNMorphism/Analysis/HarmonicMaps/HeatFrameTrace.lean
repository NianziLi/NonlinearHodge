import NonlinearBKNMorphism.Analysis.HarmonicMaps.VanishingTensionLimitRegularity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSliceNorms

/-!
# Trace and length in an orthonormal moving frame

The coframe defines the coordinate metric. Differentiating this metric
identifies its connection coefficients with the Koszul expression used
in the limiting semilinear equation. The two descriptions of the
tension then agree with the trace used in the heat-slice estimates.
-/

noncomputable section
open scoped ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open LocalCompactness EllipticLimit
open NonlinearHodge.PaperGeometry.HarmonicReduction

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Set E} {W : Set F}

private lemma frameInner_vec (A : MovingFrame E ι U) {x : E} (hx : x ∈ U)
    (v : E) (i : ι) : frameInner A.co x v (A.vec x i) = A.co x i v := by
  simp [frameInner, A.dual x hx]

theorem frame_orthonormal (A : MovingFrame E ι U) {g : E → Bil E}
    (hm : ∀ x ∈ U, ∀ v w, frameInner A.co x v w = g x v w)
    {x : E} (hx : x ∈ U) : SpatialFrame g x (A.vec x) := by
  have h (v : E) (i : ι) : g x v (A.vec x i) = A.co x i v :=
    (hm x hx _ _).symm.trans (frameInner_vec A hx v i)
  constructor
  · intro i
    rw [h, A.dual x hx, ite_eq_left rfl]
  · intro i j hij
    rw [h, A.dual x hx, ite_eq_right (Ne.symm hij)]
  · intro v
    simp only [h]
    exact A.expand x hx v

private lemma frame_metric_variation (A : MovingFrame E ι U) {x : E} (hx : x ∈ U)
    (d u v : E) :
    fderiv ℝ (fun y => frameInner A.co y u v) x d = metricVariation A x d u v := by
  let D (i : ι) (w : E) := (fderiv ℝ (fun y => A.co y i) x).flip w
  have hD (i : ι) (w : E) : HasFDerivAt (fun y => A.co y i w) (D i w) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
      ((A.coDiff x hx i).differentiableAt (by simp)).hasFDerivAt
  have h (i : ι) : HasFDerivAt (fun y => A.co y i u * A.co y i v)
      (A.co x i u • D i v + A.co x i v • D i u) x :=
    (hD i u).mul (hD i v)
  unfold frameInner metricVariation
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).fderiv,
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change A.co x i u * D i v d + A.co x i v * D i u d = D i u d * A.co x i v + A.co x i u * D i v d
  rw [add_comm, mul_comm (A.co x i v)]

theorem frame_christoffel_eq (A : MovingFrame E ι U) {x : E} (hx : x ∈ U) (u v : E) :
    coordinateChristoffel A x u v = A.conn x u v := by
  unfold coordinateChristoffel
  refine Eq.trans ?_ (A.expand x hx (A.conn x u v))
  apply Finset.sum_congr rfl
  intro i _
  have h := A.koszul x hx u v (A.vec x i)
  rw [frameInner_vec A hx, frame_metric_variation A hx,
    frame_metric_variation A hx, frame_metric_variation A hx] at h
  rw [← h, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- In the coordinate equation the first-order terms are precisely the two
connection terms of the covariant Hessian, with the source term subtracted. -/
theorem tension_frame_eq (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    {f : E → F} {x : E} (hx : x ∈ U) (hy : f x ∈ W) :
    coordinateTension A B f x =
      ∑ i, covHess A.conn B.conn f x (A.vec x i) (A.vec x i) := by
  dsimp only [coordinateTension, secondTrace, harmonicRhs, phase]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [frame_christoffel_eq A hx, frame_christoffel_eq B hy, covHess]
  abel

theorem localTension_frame_eq (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    (f : E → F) (x : E) :
    localTension A B f x =
      ∑ i, covHess A.conn B.conn f x (A.vec x i) (A.vec x i) := by
  unfold localTension tension
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [covariantHessian, covHess]
  · intro j _ hj
    simp [Ne.symm hj]

/-- The intrinsic length used in the compactness estimate is computed by
the chart metric without a choice of coordinates in the model Hilbert space. -/
theorem frameLength_metric (B : MovingFrame F κ W) {h : F → Bil F}
    (hm : ∀ y ∈ W, ∀ v w, frameInner B.co y v w = h y v w)
    {y : F} (hy : y ∈ W) (v : F) :
    frameLength B y v = Real.sqrt (h y v v) := by
  rw [← hm y hy]
  simp only [frameLength, frameInner, sq]

/-- The sum of the two separate heat-slice norms is exactly the jet
size controlling compactness, including in dimension zero. -/
theorem jetSize_frame_eq (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    {f : E → F} {x : E} {h : F → Bil F}
    (hm : ∀ y ∈ W, ∀ v w, frameInner B.co y v w = h y v w)
    (hx : x ∈ U) (hy : f x ∈ W) :
    jetSize A B f x = (frameNorms A.conn B.conn h f x (A.vec x)).1 +
      (frameNorms A.conn B.conn h f x (A.vec x)).2 := by
  have hs (v : F) : frameLength B (f x) v ^ 2 = h (f x) v v := by
    rw [← hm (f x) hy, frameLength, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp only [frameInner, sq]
  have ht : localTension A B f x = coordinateTension A B f x :=
    (localTension_frame_eq A B f x).trans (tension_frame_eq A B hx hy).symm
  dsimp only [jetSize, frameNorms]
  simp only [hs]
  rw [ht, frameLength_metric B hm hy, tension_frame_eq A B hx hy]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
