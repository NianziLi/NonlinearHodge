import NonlinearBKNMorphism.Geometry.Mabuchi.CompleteMabuchiOrbitMetric
import NonlinearBKNMorphism.Geometry.Mabuchi.UniqueMabuchiOrbitSegments
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization (RiemannianMetrics)
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open Orbit Orbit.LieChart SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- On a complete Riemannian length space with minimizing segments, the
segments to a fixed point define a continuous contraction when unique.
The resulting homotopy uses the original topology of the manifold. -/
theorem CompleteLengthMetric.contractible
    {W M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [top : TopologicalSpace M] [ChartedSpace W M] [IsManifold 𝓘(ℝ,W) ∞ M]
    [ConnectedSpace M] {g : RiemannianMetrics W M}
    (hg : CompleteLengthMetric g) (o : M)
    (hu : ∀ a : M, ∀ c : unitInterval → M, IsMinimizingSegment (lengthDistance W g) a o c →
      ∀ d : unitInterval → M, IsMinimizingSegment (lengthDistance W g) a o d → d = c) :
    ContractibleSpace M := by
  obtain ⟨d,ht,hd⟩ := hg
  change d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = top at ht
  subst top
  let := d
  obtain ⟨he,hcomplete,_,hseg⟩ := hd
  choose c hc using fun a => hseg a o
  have hcont : Continuous (fun z : unitInterval × M => c z.2 z.1) := by
    apply continuous_iff_seqContinuous.mpr
    intro u p hp
    exact tendsto_eval_of_unique W g he o ((continuous_snd.tendsto p).comp hp)
      ((continuous_fst.tendsto p).comp hp) (fun j => c (u j).2)
      (fun j => hc (u j).2) (c p.2) (hc p.2) (hu _ _ (hc p.2))
  apply (contractible_iff_id_nullhomotopic M).mpr
  exact ⟨o,⟨⟨⟨_,hcont⟩,fun a => (hc a).1,fun a => (hc a).2.1⟩⟩⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A presentation of the smooth homogeneous quotient with the pullback
of the Mabuchi pairing on componentwise normalized tangent potentials. -/
structure OrbitPresentation [ChartedSpace E G] (A : HolAction P n Y) (Ω : Forms n Y) where
  W : Submodule ℝ E
  charts : ChartedSpace W (G ⧸ A.stabilizer Ω)
  manifold : letI := charts; IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω)
  smooth : letI := charts; SmoothOrbitQuotient A Ω W
  J : (G ⧸ A.stabilizer Ω) → W →ₗ[ℝ] smoothFunctions n Y
  represents : letI := charts; ∀ q v, Represents A Ω q v (J q v)
  g : letI := charts; RiemannianMetrics W (G ⧸ A.stabilizer Ω)
  pair : ∀ q v w, g.val q v w = orbitPair (orbitForm A Ω q) (J q v) (J q w)

variable [ChartedSpace E G] [ConnectedSpace G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [FiniteDimensional ℝ E] (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (hatlas : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)

include hΩ hatlas in
theorem exists_completePresentation :
    ∃ p : OrbitPresentation A Ω, letI := p.charts; CompleteLengthMetric p.g := by
  obtain ⟨_,_,_,_,_,W,C,hM,Q,_,J,g,hJ,hg,_,hc,_⟩ := completeMabuchiOrbitMetric A hΩ hatlas
  exact ⟨⟨W,C,hM,Q,J,hJ,g,hg⟩,hc⟩

/-- The orbit map takes affinely parametrized geodesics of its induced
metric to Mabuchi geodesics. We use the metric constructed from the group
action and Ω, so no choice of metric is required from the caller. -/
def TotallyGeodesicOrbit : Prop :=
  let p := (exists_completePresentation A hΩ hatlas).choose
  letI := p.charts
  IsTotallyGeodesicOrbit A hΩ p.g

include hΩ hatlas in
/-- Every smooth presentation giving the indicated pullback pairing has
a complete length metric. Componentwise uniqueness identifies the given
tangent potentials with those used in the homogeneous construction. -/
theorem complete_presentedMetric (p : OrbitPresentation A Ω) :
    letI := p.charts; CompleteLengthMetric p.g := by
  let := p.charts
  let := p.manifold
  have he := contMDiffAt_of_mem_maximalAtlas hatlas P.one_mem
  let : IsClosed (A.stabilizer Ω : Set G) := A.stabilizer_isClosed hΩ he
  let : ConnectedSpace (G ⧸ A.stabilizer Ω) :=
    Function.Surjective.connectedSpace (QuotientGroup.mk_surjective (s := A.stabilizer Ω))
      QuotientGroup.continuous_mk
  obtain ⟨L,hD,hN⟩ := A.orbitPotentials hΩ
  obtain ⟨J,g,hJ,hg,_,hi⟩ := exists_orbitMetric p.smooth hΩ he L hD hN
  have eq (q : G ⧸ A.stabilizer Ω) (v : p.W) : p.J q v = J q v := by
    have hk : Kahler (orbitForm A Ω q) := (A.orbitPotentialClass hΩ (rep q)).2.1
    have hu := p.represents q v
    have hv := hJ q v
    exact smoothFunctions_unique hk _ _ hu.2 hv.2 fun c z hz a b =>
      (hu.1 c z hz a b).trans (hv.1 c z hz a b).symm
  have eqg (q : G ⧸ A.stabilizer Ω) (v w : p.W) :
      p.g.val q v w = g q v w := by
    rw [p.pair,eq,eq,hg]
  have hs : ∀ a : G, ContMDiff 𝓘(ℝ,p.W) 𝓘(ℝ,p.W) ∞
      (fun z : G ⧸ A.stabilizer Ω => a • z) :=
    fun _ => p.smooth.act.comp (contMDiff_const.prodMk contMDiff_id)
  refine (completeLengthMetric p.g hs ?_).1
  intro a q v w
  rw [eqg,eqg]
  exact hi a q v w

include hatlas in
/-- A version for any given atlas and its induced Mabuchi tensor,
without referring to the particular presentation selected above. -/
theorem contraction_of_presentedOrbit (p : OrbitPresentation A Ω)
    (ht : letI := p.charts; IsTotallyGeodesicOrbit A hΩ p.g) :
    ContractibleSpace (G ⧸ A.stabilizer Ω) := by
  let := p.charts
  let := p.manifold
  let : ConnectedSpace (G ⧸ A.stabilizer Ω) :=
    Function.Surjective.connectedSpace (QuotientGroup.mk_surjective (s := A.stabilizer Ω))
      QuotientGroup.continuous_mk
  have hc : CompleteLengthMetric p.g := complete_presentedMetric A hΩ hatlas p
  exact hc.contractible (project (A.stabilizer Ω) 1)
    (fun a => (uniqueMabuchiOrbitSegments A hΩ p.g ht).2 a _)

/-- Proposition 5.28, contractibility step. The contraction takes each
coset to the identity coset along its unique constant-speed minimizing
segment in the induced metric. -/
theorem totallyGeodesicOrbitContraction (ht : TotallyGeodesicOrbit A hΩ hatlas) :
    ContractibleSpace (G ⧸ A.stabilizer Ω) := by
  let p := (exists_completePresentation A hΩ hatlas).choose
  let := p.charts
  let := p.manifold
  let : ConnectedSpace (G ⧸ A.stabilizer Ω) :=
    Function.Surjective.connectedSpace (QuotientGroup.mk_surjective (s := A.stabilizer Ω))
      QuotientGroup.continuous_mk
  have hc : CompleteLengthMetric p.g := (exists_completePresentation A hΩ hatlas).choose_spec
  exact hc.contractible (project (A.stabilizer Ω) 1)
    (fun a => (uniqueMabuchiOrbitSegments A hΩ p.g ht).2 a _)

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
