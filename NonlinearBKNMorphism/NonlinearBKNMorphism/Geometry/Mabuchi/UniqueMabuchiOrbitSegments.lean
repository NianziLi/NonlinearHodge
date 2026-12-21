import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiOrbitLifts
import NonlinearBKNMorphism.Geometry.Mabuchi.StableMinimizingSegments

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

namespace ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization (RiemannianMetrics)
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit

/-- Metric characterization of a geodesic on a Riemannian manifold,
including nonminimizing geodesics. The speed is fixed on the entire
interval, and the distance condition is local at each parameter. -/
def IsAffineSegment {M : Type*} (d : M → M → ℝ) (c : Seg → M) : Prop :=
  ∃ v : ℝ, 0 ≤ v ∧ ∀ t : Seg, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ r ∈ U,
    d (c s) (c r) = dist s r * v

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma affine_of_minimizing {M : Type*} [TopologicalSpace M] [ChartedSpace W M]
    (g : RiemannianMetrics W M) {a b : M} {c : unitInterval → M}
    (hc : IsMinimizingSegment (lengthDistance W g) a b c) :
    IsAffineSegment (lengthDistance W g) c := by
  have hn : 0 ≤ lengthDistance W g a b := by
    apply Real.sInf_nonneg
    rintro L ⟨γ,_,_,_,rfl⟩
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  exact ⟨_,hn,fun _ => ⟨univ,univ_mem,fun s _ r _ => hc.2.2 s r⟩⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} [CompactSpace Y] [T2Space Y]
    (A : HolAction P n Y) {Ω : Forms n Y}

/-- The intrinsic, connection-based formulation. The two curves in the
totally geodesic submanifold are the actual images of the given coset
curves. No ambient potential equation or endpoint normalization is
assumed for either curve. -/
theorem uniqueSmoothMabuchiOrbitSegments (hΩ : Kahler Ω)
    (N : MabuchiSubmanifold (orbitReference hΩ)) (hN : TotallyGeodesic N)
    (c d : Seg → G ⧸ A.stabilizer Ω)
    (a b : Seg → HZero (orbitReference hΩ))
    (ha : AffineGeodesic N a) (hb : AffineGeodesic N b)
    (hca : ∀ (t : Seg) p z, z ∈ (chrt n p).target →
      kahlerAt (orbitReference hΩ) (a t).val p z = formOrbit A Ω (c t) (preferred n p) z)
    (hdb : ∀ (t : Seg) p z, z ∈ (chrt n p).target →
      kahlerAt (orbitReference hΩ) (b t).val p z = formOrbit A Ω (d t) (preferred n p) z)
    (h0 : c t0 = d t0) (h1 : c t1 = d t1) : c = d :=
  orbit_curve_unique A hΩ (segment_of_induced hΩ N hN a ha hca)
    (segment_of_induced hΩ N hN b hb hdb) h0 h1

variable [ChartedSpace W (G ⧸ A.stabilizer Ω)]

/-- Geodesic-preserving formulation of total geodesy for the actual
orbit map and the given Riemannian metric on the quotient. The target
condition is the smooth Mabuchi equation, without any specified lifts
at the endpoints. The connection formulation of the target condition
is handled by segment_of_induced. -/
def IsTotallyGeodesicOrbit (hΩ : Kahler Ω) (h : RiemannianMetrics W (G ⧸ A.stabilizer Ω)) :
    Prop :=
  ∀ c : Seg → G ⧸ A.stabilizer Ω, IsAffineSegment (lengthDistance W h) c →
    IsMabuchiSegment hΩ (formOrbit A Ω ∘ c)

/-- The smooth potential comparison applies to every affinely
parametrized intrinsic geodesic. The second conclusion is the exact
uniqueness premise for stable evaluation of minimizing segments.
The proof needs no completeness, reductivity or prior choice of
normalized potentials, so it applies in particular to the pullback
of the Mabuchi metric on a totally geodesic homogeneous orbit. -/
theorem uniqueMabuchiOrbitSegments (hΩ : Kahler Ω)
    (h : RiemannianMetrics W (G ⧸ A.stabilizer Ω)) (ht : IsTotallyGeodesicOrbit A hΩ h) :
    (∀ c d : Seg → G ⧸ A.stabilizer Ω, IsAffineSegment (lengthDistance W h) c →
      IsAffineSegment (lengthDistance W h) d → c t0 = d t0 → c t1 = d t1 → c = d) ∧
    ∀ a b : G ⧸ A.stabilizer Ω, ∀ c : unitInterval → G ⧸ A.stabilizer Ω,
      IsMinimizingSegment (lengthDistance W h) a b c →
      ∀ d : unitInterval → G ⧸ A.stabilizer Ω,
        IsMinimizingSegment (lengthDistance W h) a b d → d = c := by
  have hu (c d : Seg → G ⧸ A.stabilizer Ω) (hc : IsAffineSegment (lengthDistance W h) c)
      (hd : IsAffineSegment (lengthDistance W h) d) (h0 : c t0 = d t0)
      (h1 : c t1 = d t1) : c = d := orbit_curve_unique A hΩ (ht c hc) (ht d hd) h0 h1
  refine ⟨hu,?_⟩
  intro a b c hc d hd
  exact hu d c (affine_of_minimizing h hd) (affine_of_minimizing h hc)
    (hd.1.trans hc.1.symm) (hd.2.1.trans hc.2.1.symm)

end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
