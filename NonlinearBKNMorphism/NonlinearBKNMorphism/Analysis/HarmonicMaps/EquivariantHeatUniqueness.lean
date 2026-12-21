import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDistanceComparison
import NonlinearBKNMorphism.Analysis.HarmonicMaps.ContinuousHeatComparison
import NonlinearBKNMorphism.Analysis.HarmonicMaps.JointDistanceHessian
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantRiemannianDistance
import NonlinearBKNMorphism.Geometry.Coverings.UniversalDeck
noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic CompactRealFormMetricDescent
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]
  [T2Space Y] [SimplyConnectedSpace Y]
  {g : D → Bil S.model} {h : Y → Bil F}
  {u v : D × ℝ → Y} {a b a' b' : D × ℝ → ℝ} {s T T' : ℝ}

local notation "halfDistSq" => Hadamard.GeodesicallyComplete.D

private lemma half_self (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h) (p : Y) :
    halfDistSq h (p,p) = 0 := by
  have hz := C.log_exp hn p 0
  rw [C.exp_zero hn] at hz
  rw [C.D_eq_log hn,hz]
  simp

private lemma eq_of_half_nonpos (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    {p q : Y} (hle : halfDistSq h (p,q) ≤ 0) : p = q := by
  have hz : C.log hn q p = 0 := by
    by_contra hne
    rw [C.D_eq_log hn] at hle
    exact not_lt_of_ge hle (half_pos (hn.pos _ _ hne))
  have he := C.exp_log hn q p
  rw [hz,C.exp_zero hn] at he
  exact he.symm

/-- For a pair of flows the half squared Riemannian distance satisfies
the scalar heat inequality at every positive time, including coincidence points. -/
theorem distanceHeatPoint (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    {I : Set ℝ} (ho : IsOpen I) {w : S.carrier × ℝ → ℝ}
    (hw : ∀ d t, t ∈ I → w (π d,t) = halfDistSq h (u (d,t),v (d,t))) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    IsSmoothRiemannianMetric S.model g →
    MetricHeatFlowOn g h u a b I → MetricHeatFlowOn g h v a' b' I →
    ∀ y t, t ∈ I → ScalarHeatPoint S 0 w y t :=
  convexPairPointwise (S := S) hπ surj ho (C.D_smooth hn) (C.jointDistanceHessian hn) hw

variable [CompactSpace S.carrier]

/-- Uniqueness uses only descent of the mutual distance. Both solutions
are continuous up to the common initial time. No regularity of their
derivatives at that time, or of the descended distance, is assumed. -/
theorem heatUniquenessOfDistance (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    (cu : ContinuousOn u (univ ×ˢ Ico s T)) (cv : ContinuousOn v (univ ×ˢ Ico s T'))
    (h₀ : ∀ d, u (d,s) = v (d,s))
    (hd : ∀ x y t, t ∈ Ioo s (min T T') → π x = π y →
      halfDistSq h (u (x,t),v (x,t)) = halfDistSq h (u (y,t),v (y,t))) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    IsSmoothRiemannianMetric S.model g →
    MetricHeatFlowOn g h u a b (Ioo s T) → MetricHeatFlowOn g h v a' b' (Ioo s T') →
    ∀ x t, t ∈ Ioo s (min T T') → u (x,t) = v (x,t) := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  intro hg H J
  let f := fun p => halfDistSq h (u p,v p)
  have hc : ContinuousOn f (univ ×ˢ Ico s (min T T')) := by
    have hu := cu.mono (Set.prod_mono Subset.rfl (Ico_subset_Ico_right (min_le_left T T')))
    have hv := cv.mono (Set.prod_mono Subset.rfl (Ico_subset_Ico_right (min_le_right T T')))
    exact (C.D_smooth hn).continuous.comp_continuousOn (hu.prodMk hv)
  have hz (x) : f (x,s) = 0 := by
    unfold f
    rw [h₀,half_self C hn]
  have he (x y t) (ht : t ∈ Ico s (min T T')) (hxy : π x = π y) : f (x,t) = f (y,t) := by
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,hz,hz]
    exact hd x y t ⟨e,ht.2⟩ hxy
  have Hu := restrictHeatFlow H (Ioo_subset_Ioo_right (min_le_left T T'))
  have Hv := restrictHeatFlow J (Ioo_subset_Ioo_right (min_le_right T T'))
  have hcomp := continuousHeatComparison (S := S) hπ surj f hc he (fun x => (hz x).le)
    (fun _ hw => distanceHeatPoint (S := S) hπ surj C hn isOpen_Ioo hw hg Hu Hv)
  exact fun x t ht => eq_of_half_nonpos C hn (hcomp x t ht)

omit [CompactSpace S.carrier] [FiniteDimensional ℝ F] [T2Space Y] [SimplyConnectedSpace Y] in
/-- Once the maps agree at all times of the overlap, the descended
energy and squared speed agree there as well. -/
theorem commonHeatDensities (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {e q e' q' : S.carrier × ℝ → ℝ}
    (he : ∀ x t, t ∈ Ioo s (min T T') → u (x,t) = v (x,t)) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    IsSmoothRiemannianMetric S.model g →
    MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo s T) →
    MetricHeatFlowOn g h v (fun z => e' (π z.1,z.2)) (fun z => q' (π z.1,z.2)) (Ioo s T') →
    ∀ y t, t ∈ Ioo s (min T T') → e (y,t) = e' (y,t) ∧ q (y,t) = q' (y,t) := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  intro hg H J
  exact flowDensities_eq hg surj isOpen_Ioo
    (restrictHeatFlow H (Ioo_subset_Ioo_right (min_le_left T T')))
    (restrictHeatFlow J (Ioo_subset_Ioo_right (min_le_right T T'))) he

/-- On a universal covering it suffices that the two flows be equivariant
for the same representation into a group acting by Riemannian isometries.
Their common time of commencement is arbitrary. -/
theorem equivariantHeatUniqueness [SimplyConnectedSpace D]
    (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    {G : Type*} [Group G] [MulAction G Y] (ρ : deckGroup π →* G)
    (hs : ∀ k : G, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (fun p : Y => k • p))
    (hinv : ∀ (k : G) (p : Y) (V W : F),
      h (k • p) (chartDifferential F F (fun z : Y => k • z) p V)
        (chartDifferential F F (fun z : Y => k • z) p W) = h p V W)
    (cu : ContinuousOn u (univ ×ˢ Ico s T)) (cv : ContinuousOn v (univ ×ˢ Ico s T'))
    (h₀ : ∀ d, u (d,s) = v (d,s))
    (eu : ∀ (γ : deckGroup π) x t, t ∈ Ioo s T → u (γ • x,t) = ρ γ • u (x,t))
    (ev : ∀ (γ : deckGroup π) x t, t ∈ Ioo s T' → v (γ • x,t) = ρ γ • v (x,t)) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    IsSmoothRiemannianMetric S.model g →
    MetricHeatFlowOn g h u a b (Ioo s T) → MetricHeatFlowOn g h v a' b' (Ioo s T') →
    ∀ x t, t ∈ Ioo s (min T T') → u (x,t) = v (x,t) := by
  refine heatUniquenessOfDistance (S := S) hπ surj C hn cu cv h₀ ?_
  intro x y t ht hxy
  let : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  obtain ⟨γ,rfl⟩ := deckGroup_transitive hπ x y hxy
  rw [eu γ _ _ ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    ev γ _ _ ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩]
  simp only [Hadamard.GeodesicallyComplete.D,distance_smul_eq hs hinv]

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
