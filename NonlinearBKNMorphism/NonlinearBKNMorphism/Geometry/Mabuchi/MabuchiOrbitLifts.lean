import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiOrbitReference
import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiEndpointCorrection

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

open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- The smooth Mabuchi geodesic equation for a path of forms. These are
the joint smoothness, time derivatives, strict spatial positivity and
potential equation from GeodesicPotentialLift, in the reference form's
own chart coefficients. There is no prescribed choice of representatives. -/
def IsMabuchiSegment {Ω : Forms n Y} (hΩ : Kahler Ω) (γ : Seg → Forms n Y) : Prop :=
  ∃ u v w : ℝ → Y → ℝ,
    SegmentSolution (orbitReference hΩ) u v w ∧ Joint n v ∧ Joint n w ∧
    ∀ (t : Seg) p z, z ∈ (chrt n p).target →
      kahlerAt (orbitReference hΩ) (u t.val) p z = γ t (preferred n p) z

/-- Connection formulation of total geodesy. A curve satisfying the
intrinsic affine equation in the induced metric has the preceding
smooth ambient lift. Only the representation of that one path is used. -/
theorem segment_of_induced [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} (hΩ : Kahler Ω) {γ : Seg → Forms n Y}
    (N : MabuchiSubmanifold (orbitReference hΩ)) (hN : TotallyGeodesic N)
    (c : Seg → HZero (orbitReference hΩ)) (hc : AffineGeodesic N c)
    (he : ∀ (t : Seg) p z, z ∈ (chrt n p).target →
      kahlerAt (orbitReference hΩ) (c t).val p z = γ t (preferred n p) z) :
    IsMabuchiSegment hΩ γ := by
  have rep (t : Seg) :
      NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift.Represents (c t) (c t).val :=
    ⟨(c t).property.1,fun _ _ _ => rfl⟩
  obtain ⟨u,v,w,hu,hv,hw,_,_,hs⟩ :=
    liftByComponents (orbitReference hΩ) N hN c hc _ _ (rep t0) (rep t1)
  exact ⟨u,v,w,⟨hu,fun t => (hs t).1,fun t => (hs t).2.2.1,
    fun t => (hs t).2.2.2.2⟩,hv,hw,
    fun t p z hz => ((hs t).2.1.2 p z hz).trans (he t p z hz)⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} [CompactSpace Y] [T2Space Y]
    (A : HolAction P n Y) {Ω : Forms n Y}

/-- Equality of the actual endpoints in the orbit is enough. The two
smooth lifts may differ by distinct constants on different components
of the compact manifold at either endpoint. -/
theorem orbit_curve_unique (hΩ : Kahler Ω) {c d : Seg → G ⧸ A.stabilizer Ω}
    (hc : IsMabuchiSegment hΩ (formOrbit A Ω ∘ c))
    (hd : IsMabuchiSegment hΩ (formOrbit A Ω ∘ d))
    (h0 : c t0 = d t0) (h1 : c t1 = d t1) : c = d := by
  obtain ⟨u,v,w,h,hv,_,hu⟩ := hc
  obtain ⟨U,V,W,H,_,_,hU⟩ := hd
  have hb (t : Seg) (ht : c t = d t) (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
      kahlerAt (orbitReference hΩ) (U t.val) p z =
        kahlerAt (orbitReference hΩ) (u t.val) p z := by
    rw [hU t p z hz,hu t p z hz,Function.comp_apply,Function.comp_apply,ht]
  have he := h.equal_forms hv H (hb t0 h0) (hb t1 h1)
  funext t
  apply coset_eq_of_preferred A hΩ
  intro p z hz
  exact (hu t p z hz).symm.trans ((he t p z hz).trans (hU t p z hz))

end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
