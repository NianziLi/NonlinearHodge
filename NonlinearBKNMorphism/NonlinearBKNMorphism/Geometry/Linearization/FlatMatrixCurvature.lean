import NonlinearBKNMorphism.Geometry.Linearization.FlatTangent

/-!
The coefficient of the original flat connection is minus the vertical
derivative of the nonlinear lift. The equality holds as a germ and thus
also identifies the curvature, including both first derivative terms.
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

variable [CompleteSpace E] (h : A.LinearHarmonic)

include h in
theorem flatMatrix_eq_linearization (i : ι) {t : B} (ht : t ∈ (A.baseChart i).target)
    (v : B) : A.flatMatrix i v t = (-lin (A.data i).flatLift) v t := by
  have ha := A.adapted i t ht
  unfold flatMatrix
  rw [← (h.localEquations i t ht).adjoint v]
  change -jet ((A.data i).H v) t - jet ((A.data i).T v) t - jet ((A.data i).U v) t =
    -jet ((A.data i).H v + (A.data i).T v + (A.data i).U v) t
  rw [((ha.hreg v).add (ha.treg v)).jet_add (ha.ureg v), (ha.hreg v).jet_add (ha.treg v)]
  abel

include h in
theorem flatMatrix_curvature (i : ι) {t : B} (ht : t ∈ (A.baseChart i).target)
    (v w : B) (a : E) :
    matrixCurvature (A.flatMatrix i) v w t a =
      matrixCurvature (-lin (A.data i).flatLift) v w t a := by
  have d (b c : B) :
      derivEnd (A.flatMatrix i b) c t a =
        derivEnd ((-lin (A.data i).flatLift) b) c t a := by
    have hg : (fun z => A.flatMatrix i b z a) =ᶠ[𝓝 t]
        fun z => (-lin (A.data i).flatLift) b z a := by
      filter_upwards [(A.baseChart i).open_target.eventually_mem ht] with z hz
      rw [A.flatMatrix_eq_linearization h i hz]
    exact DFunLike.congr_fun (hg.fderiv_eq (𝕜 := ℝ)) c
  rw [matrixCurvature, matrixCurvature, d, d,
    A.flatMatrix_eq_linearization h i ht v,A.flatMatrix_eq_linearization h i ht w]

end NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas
