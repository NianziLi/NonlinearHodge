import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleAtlasReconstruction

/-! # The local twisting map on the native vertical tangent

The inner product and distance used below are pulled back from the
smooth model by the reconstruction frame.
-/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {W V H K Z : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
  (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
  (hx : x ∈ a.chart.source)
  {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W}
  {y : H × K}
  (c : SmoothChartAt energy q transition field Z (chartAt S.model (D.projection x) (D.projection x)) y)

local notation "U" => TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x

omit [IsScalarTower ℝ ℂ W] in
private theorem chartB_square (v : V) : c.B (c.B v) = -v := by
  obtain ⟨w, rfl⟩ := c.comparison.surjective v
  rw [c.B_on_chart, c.B_on_chart, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

/-- The two transported complex structures anticommute. Their normalized
twist intertwines them and preserves the reconstructed inner product. -/
theorem localTwist_laws :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    (∀ v, A (A v) = -v) ∧ (∀ v, B (B v) = -v) ∧ (∀ v, B (A v) = -(A (B v))) ∧
    (∀ v, HitchinTwist.twist A B (A v) = B (HitchinTwist.twist A B v)) ∧
    (∀ u v, @inner ℝ V _ (e (HitchinTwist.twist A B u)) (e (HitchinTwist.twist A B v)) =
      @inner ℝ V _ (e u) (e v)) := by
  intro e A B
  have eA (v : U) : e (A v) = c.A (e v) := transportEnd_map e c.A.toLinearMap v
  have eB (v : U) : e (B v) = c.B (e v) := transportEnd_map e c.B.toLinearMap v
  have hA (v : U) : A (A v) = -v := by
    apply e.injective
    rw [eA, eA, c.A_square, map_neg]
  have hB (v : U) : B (B v) = -v := by
    apply e.injective
    rw [eB, eB, chartB_square c, map_neg]
  have anti (v : U) : B (A v) = -(A (B v)) := by
    apply e.injective
    rw [eB, eA, map_neg, eA, eB, c.anticommute]
  refine ⟨hA, hB, anti, HitchinTwist.twist_intertwines A B hA hB anti, ?_⟩
  have ht (v : U) : e (HitchinTwist.twist A B v) =
      HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap (e v) :=
    twist_transport e c.A.toLinearMap c.B.toLinearMap v
  intro u v
  rw [ht, ht]
  exact c.reconstruction.isometry (e u) (e v)

/-- The twist preserves distances measured in the reconstruction frame. -/
theorem localTwist_dist :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    ∀ u v, dist (e (HitchinTwist.twist A B u)) (e (HitchinTwist.twist A B v)) =
      dist (e u) (e v) := by
  intro e A B u v
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact (localTwist_laws a hx c).2.2.2.2 (u - v) (u - v)

/-- In the metric induced by the smooth chart, the twist is an isometry. -/
theorem localTwist_isometry :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    let m := MetricSpace.induced e e.injective inferInstance
    letI : PseudoEMetricSpace U := m.toPseudoMetricSpace.toPseudoEMetricSpace
    Isometry (HitchinTwist.twist A B) := by
  intro e A B m
  exact (@isometry_iff_dist_eq U U m.toPseudoMetricSpace m.toPseudoMetricSpace
    (HitchinTwist.twist A B)).mpr (localTwist_dist a hx c)

/-- The difference of the transported complex structures scales every
vector by the exact factor √2 in the pulled-back norm. -/
theorem localTwist_norm_difference :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    ∀ v, ‖e ((A - B) v)‖ = Real.sqrt 2 * ‖e v‖ := by
  intro e A B v
  rw [LinearMap.sub_apply, map_sub]
  change ‖e (transportEnd e c.A.toLinearMap v) - e (transportEnd e c.B.toLinearMap v)‖ = _
  rw [transportEnd_map, transportEnd_map]
  exact HitchinTwist.norm_difference_apply c.A.toLinearMap c.B.toLinearMap c.A_square (chartB_square c) c.anticommute
    c.A_orthogonal c.B_orthogonal (e v)

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
