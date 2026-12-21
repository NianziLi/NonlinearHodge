import NonlinearBKNMorphism.Geometry.Mabuchi.HomogeneousPathLengths
import NonlinearBKNMorphism.Geometry.Mabuchi.HomogeneousMinimizingSegments
import NonlinearBKNMorphism.Geometry.Mabuchi.HolomorphicOrbitPotentialClass
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitMabuchiMetric

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization (RiemannianMetrics)
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open Orbit Orbit.LieChart

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

section HomogeneousDistance

variable {W M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace M] [ChartedSpace W M]

/-- Completeness and existence of constant-speed minimizing segments for
the actual infimum of all C¹ path lengths. The topology on the manifold
must agree with the topology of this distance. -/
def CompleteLengthMetric (g : RiemannianMetrics W M) : Prop :=
  ∃ d : MetricSpace M,
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) ∧
    letI := d
    lengthDistance W g = (dist : M → M → ℝ) ∧
    CompleteSpace M ∧ ProperSpace M ∧
    ∀ p q : M, ∃ c, IsMinimizingSegment (lengthDistance W g) p q c

/-- A transitive isometric action yields compact balls of a common radius.
The approximate midpoint property then gives compactness at every radius
and converts the length distance into a geodesic metric. -/
theorem completeLengthMetric [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,W) ∞ M]
    [T2Space M] [ConnectedSpace M]
    {G : Type*} [Group G] [MulAction G M] [MulAction.IsPretransitive G M]
    (g : RiemannianMetrics W M)
    (hs : ∀ a : G, ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (fun z : M => a • z))
    (hinv : ∀ (a : G) (q : M) (v w : W),
      g.val (a • q) (chartDifferential W W (fun z : M => a • z) q v)
        (chartDifferential W W (fun z : M => a • z) q w) = g.val q v w) :
    CompleteLengthMetric g ∧
      ∀ (a : G) (p q : M), lengthDistance W g (a • p) (a • q) = lengthDistance W g p q := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace W M
  let : T3Space M := inferInstance
  let : MetricSpace M := metricOf g
  have hd := metricOf_edist g
  have he := lengthDistance_eq_dist g hd
  have ha := metricOf_smul g hs hinv
  have hm := approximateMidpoint g.val hd
  have hp := properSpace_of_midpoints (uniform_compact_ball ha) hm
  refine ⟨⟨metricOf g,metricOf_topology g,he,inferInstance,hp,?_⟩,?_⟩
  · rw [he]
    exact exists_minimizingSegment hm
  · rw [he]
    exact ha

end HomogeneousDistance

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E G] {P : LieChart G E}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

omit [ChartedSpace E G] in
theorem orbitForm_injective (A : HolAction P n Y) (Ω : Forms n Y) :
    Function.Injective (orbitForm A Ω) := by
  intro p q he
  have he' : A.orbit Ω (rep p) = A.orbit Ω (rep q) := he
  refine (project_rep p).symm.trans (Eq.trans ?_ (project_rep q))
  apply (project_eq _ _ _).mpr
  change A.orbit Ω ((rep p)⁻¹ * rep q) = Ω
  rw [A.orbit_mul,← he',← A.orbit_mul,inv_mul_cancel,A.orbit_one]

/-- The homogeneous metric on the orbit is the pullback of the
volume-normalized L² pairing on tangent potentials. In particular, its
length distance induces the quotient topology and is complete. This
metric assertion does not require total geodesy or a real form. -/
theorem completeMabuchiOrbitMetric [ConnectedSpace G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [FiniteDimensional ℝ E] (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (hatlas : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G) :
    IsClosed (A.stabilizer Ω : Set G) ∧
    Function.Injective (orbitForm A Ω) ∧
    range (orbitForm A Ω) = range (A.orbit Ω) ∧
    (∀ q, InducedOrbit.PotentialClass Ω (orbitForm A Ω q)) ∧
    (∀ (η : Forms n Y) (h : H0 η Ω),
      letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
      Topology.IsClosedEmbedding (A.j h)) ∧
    ∃ (W : Submodule ℝ E) (_ : ChartedSpace W (G ⧸ A.stabilizer Ω)),
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω) ∧
      SmoothOrbitQuotient A Ω W ∧
      (∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
        (p : D → G ⧸ A.stabilizer Ω) (x : D),
        ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,W) ∞ p x →
        ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
          ContDiffAt ℝ ∞ (fun t : D × Coord n =>
            orbitForm A Ω (p t.1) c t.2 a b) (x,z)) ∧
      ∃ (J : (G ⧸ A.stabilizer Ω) → W →ₗ[ℝ] smoothFunctions n Y)
        (g : RiemannianMetrics W (G ⧸ A.stabilizer Ω)),
        (∀ q v, Represents A Ω q v (J q v)) ∧
        (∀ q v w, g.val q v w = orbitPair (orbitForm A Ω q) (J q v) (J q w)) ∧
        (∀ (a : G) q v w, g.val (a • q)
          (chartDifferential W W (fun x => a • x) q v)
          (chartDifferential W W (fun x => a • x) q w) = g.val q v w) ∧
        CompleteLengthMetric g ∧
        ∀ (a : G) p q, lengthDistance W g (a • p) (a • q) = lengthDistance W g p q := by
  have he := contMDiffAt_of_mem_maximalAtlas hatlas P.one_mem
  have hK := A.stabilizer_isClosed hΩ he
  refine ⟨hK,orbitForm_injective A Ω,?_,fun q => A.orbitPotentialClass hΩ (rep q),
    fun η h => A.j_isClosedEmbedding h,?_⟩
  · exact Subset.antisymm (range_subset_iff.mpr fun q => ⟨rep q,rfl⟩)
      (range_subset_iff.mpr fun a => ⟨_,orbitForm_project A Ω a⟩)
  obtain ⟨W,c,hM,Q⟩ := smoothOrbitQuotient_of_atlas A hΩ hatlas
  refine ⟨W,c,hM,Q,fun _ _ _ _ _ hp => Q.joint hΩ he hp,?_⟩
  obtain ⟨L,hD,hN⟩ := A.orbitPotentials hΩ
  obtain ⟨J,g,hJ,hg,hr,hi⟩ := exists_orbitMetric Q hΩ he L hD hN
  let : IsClosed (A.stabilizer Ω : Set G) := hK
  let : ConnectedSpace (G ⧸ A.stabilizer Ω) :=
    Function.Surjective.connectedSpace (QuotientGroup.mk_surjective (s := A.stabilizer Ω))
      QuotientGroup.continuous_mk
  have hs : ∀ a : G, ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞
      (fun z : G ⧸ A.stabilizer Ω => a • z) :=
    fun _ => Q.act.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨J,⟨g,hr⟩,hJ,hg,hi,completeLengthMetric ⟨g,hr⟩ hs hi⟩

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
