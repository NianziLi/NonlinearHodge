import NonlinearBKNMorphism.Geometry.Subbundles.KahlerCriteria
import NonlinearBKNMorphism.Examples.Projective537Vertical

/-!
# Compression of the unitary connection in the projective degree formula

An adapted orthonormal frame identifies the projected connection matrix
with the compression by the isometric inclusion. Recentring a base chart
at zero leaves its first derivative unchanged. Consequently the Chern
form entering the projective pushforward is exactly the form used in
the harmonic subbundle criterion.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted.Gauges

open Matrix Bochner MetricTensor MeasureTheory Coupling.Global Graphs.Hamiltonian
open scoped Matrix Matrix.Norms.Elementwise Manifold Topology ContDiff InnerProductSpace

variable {B S U V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (e : OrthonormalBasis (U ⊕ V) ℂ E) (d : OrthonormalBasis U ℂ G)
    (j : G →ₗᵢ[ℂ] E)

local instance completeFrame {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

/-- Matrix action in a fixed orthonormal frame. -/
def action : Mat U V →L[ℝ] E →L[ℂ] E :=
  ((LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toLin e.toBasis e.toBasis).toLinearMap).restrictScalars ℝ).toContinuousLinearMap

theorem compressed_trace (hj : ∀ u, j (d u) = e (.inl u)) (m : Mat U V) :
    LinearMap.trace ℂ G (Projective537.compress j (action e m)).toLinearMap =
      m.toBlocks₁₁.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ d.toBasis]
  congr 1
  ext a b
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  change ⟪d a, j.toContinuousLinearMap.adjoint (action e m (j (d b)))⟫_ℂ =
    m (.inl a) (.inl b)
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪j (d a), action e m (j (d b))⟫_ℂ = _
  rw [hj, hj]
  have h := congrFun (congrFun (LinearMap.toMatrix_toLin e.toBasis e.toBasis m)
    (.inl a)) (.inl b)
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] at h
  exact h

omit [FiniteDimensional ℂ G] in
private theorem traced_curvature (K : Projective537.Gauge B G) (a b : B) :
    LinearMap.trace ℂ G (Projective537.curvature K 0 a b).toLinearMap =
      LinearMap.trace ℂ G (fderiv ℝ K 0 a b - fderiv ℝ K 0 b a).toLinearMap := by
  let X := (K 0 a).toLinearMap
  let Y := (K 0 b).toLinearMap
  change LinearMap.trace ℂ G ((fderiv ℝ K 0 a b - fderiv ℝ K 0 b a).toLinearMap +
    X * Y - Y * X) = _
  rw [map_sub, map_add, LinearMap.trace_mul_comm ℂ X Y, add_sub_cancel_right]

/-- The same connection, expressed as endomorphisms of E in real
coordinates whose origin is the point in question. -/
def recentered (A : B → B →L[ℝ] Mat U V) (x : B) : Projective537.Gauge B E :=
  fun y => (action e).comp (A (x+y))

private theorem translate {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (A : B → B →L[ℝ] M) (L : M →L[ℝ] N)
    (x : B) (hA : DifferentiableAt ℝ A x) :
    HasFDerivAt (fun y => L.comp (A (x+y)))
      ((ContinuousLinearMap.compL ℝ B M N L).comp (fderiv ℝ A x)) (0 : B) := by
  have hs : HasFDerivAt (fun y => A (x + y)) (fderiv ℝ A x) (0 : B) := by
    have ha : HasFDerivAt A (fderiv ℝ A x) (x + 0) := by simpa using hA.hasFDerivAt
    exact ha.comp (0 : B) ((hasFDerivAt_id (0 : B)).const_add x)
  exact (ContinuousLinearMap.compL ℝ B M N L).hasFDerivAt.comp (0 : B) hs

theorem recentered_differentiable (A : B → B →L[ℝ] Mat U V) (x : B)
    (hA : DifferentiableAt ℝ A x) : DifferentiableAt ℝ (recentered e A x) 0 := by
  exact (translate A (action e) x hA).differentiableAt

theorem induced_chern (hj : ∀ u, j (d u) = e (.inl u))
    (A : B → B →L[ℝ] Mat U V) (x : B) (hA : DifferentiableAt ℝ A x) (a b : B) :
    Projective537.firstChern (Projective537.induced (recentered e A x) j) 0 a b =
      -(fderiv ℝ A x a b - fderiv ℝ A x b a).toBlocks₁₁.trace.im / (2 * Real.pi) := by
  let L := (Projective537.compress j).comp (action e)
  rw [Projective537.firstChern, traced_curvature]
  change -(LinearMap.trace ℂ G
    (fderiv ℝ (fun y => L.comp (A (x + y))) 0 a b -
    fderiv ℝ (fun y => L.comp (A (x + y))) 0 b a).toLinearMap).im / _ = _
  erw [(translate A L x hA).fderiv]
  change -(LinearMap.trace ℂ G (L (fderiv ℝ A x a b) -
    L (fderiv ℝ A x b a)).toLinearMap).im / _ = _
  rw [← map_sub]
  exact congrArg (fun z : ℂ => -z.im / (2 * Real.pi)) (compressed_trace e d j hj _)

private theorem action_skew (m : Mat U V) (v w : E) :
    ⟪action e (skew m) v, w⟫_ℂ + ⟪v, action e (skew m) w⟫_ℂ = 0 := by
  change ⟪Matrix.toLin e.toBasis e.toBasis (skew m) v, w⟫_ℂ +
    ⟪v, Matrix.toLin e.toBasis e.toBasis (skew m) w⟫_ℂ = 0
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toLin_conjTranspose e e,
    show (skew m)ᴴ = -(skew m) by simp [skew], map_neg,
    LinearMap.neg_apply, inner_neg_right, neg_add_cancel]

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℝ,B) ∞ S] (H : Gauges B S U V)

def projectiveGauge (s : S) : Projective537.Gauge B E :=
  recentered e (localForm (H.connection (H.atPoint s)) (chartAt B s)) (chartAt B s s)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [IsManifold 𝓘(ℝ, B) ∞ S] in
private theorem local_comp {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (A : S → B →L[ℝ] M) (L : M →L[ℝ] M) (c : OpenPartialHomeomorph S B)
    (x : B) (h : ContDiffAt ℝ 1 (localForm A c) x) :
    DifferentiableAt ℝ (localForm (fun y => L.comp (A y)) c) x :=
  (ContinuousLinearMap.compL ℝ B M M L).differentiableAt.comp x (h.differentiableAt one_ne_zero)

theorem connection_differentiable (s : S) :
    DifferentiableAt ℝ (localForm (H.connection (H.atPoint s)) (chartAt B s)) (chartAt B s s) := by
  have h := H.smoothA _ s (H.mem s) (chartAt B s) contMDiffOn_chart_symm
    (chartAt B s s) ((chartAt B s).map_source (mem_chart_source _ _))
    ((chartAt B s).left_inv (mem_chart_source _ _))
  exact local_comp _ realConnection _ _ h

theorem projectiveGauge_differentiable (s : S) :
    DifferentiableAt ℝ (H.projectiveGauge e s) 0 :=
  recentered_differentiable e _ _ (H.connection_differentiable s)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem projectiveGauge_unitary (s : S) :
    Projective537.unitaryAt (H.projectiveGauge e s) 0 := by
  intro a v w
  exact action_skew e _ v w

theorem firstChern_induced (hj : ∀ u, j (d u) = e (.inl u)) (s : S) :
    Projective537.firstChern (Projective537.induced (H.projectiveGauge e s) j) 0 =
      H.firstChern s := by
  funext a b
  rw [projectiveGauge, induced_chern e d j hj _ _ (H.connection_differentiable s)]
  simp only [firstChern, projected_trace, exterior]
  rfl

end NonlinearBKNMorphism.Subbundles.Adapted.Gauges
