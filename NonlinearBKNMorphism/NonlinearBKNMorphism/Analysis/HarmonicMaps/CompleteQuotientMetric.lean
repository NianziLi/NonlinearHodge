import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanGeodesicRays
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactFormTangent

/-! The metric on the homogeneous space itself. Its completeness is
proved by solving the spray equation for every initial tangent vector.
The topological conclusion is established separately without assuming
that the compact subgroup is maximal. -/

noncomputable section
open Filter ChartedSpace IsManifold
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
  (hG : IsComplexReductive E G) (S : Subgroup G) [ChartedSpace X S]
  [LieGroup 𝓘(ℝ,X) ∞ S] [CompactSpace S]
  (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
  (hsplit : Function.Bijective (fun z : X × X =>
    differential X E S.subtype z.1 + Complex.I • differential X E S.subtype z.2))

include hG hi hsplit in
theorem complete_quotient
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G ⧸ S)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W) :
    ∃ h : (G ⧸ S) → W →L[ℝ] W →L[ℝ] ℝ,
      IsSmoothRiemannianMetric W h ∧
      (∀ (a : G) (q : G ⧸ S) (v w : W),
        h (a • q)
          (chartDifferential W W (fun p : G ⧸ S => a • p) q v)
          (chartDifferential W W (fun p : G ⧸ S => a • p) q w) = h q v w) ∧
      (∀ g : G, Function.Bijective (translatedFrame X E S W g)) ∧
      GeodesicallyComplete h ∧ NPC h := by
  obtain ⟨h,hm,hinv,hJ,_,_,_,_,hn⟩ :=
    exists_nonpositive_invariantMetric X E S W hi hsplit hπ hs
  refine ⟨h,hm,hinv,hJ,?_,?_⟩
  · rintro ⟨q,v⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x,hx⟩ := (hJ g).2 v
    rw [← quotientFrame_eq_translatedFrame X E S W hπ hs] at hx
    obtain ⟨f,h0,ha,ht,hd,_⟩ := canonicalLine hG (Complex.I • differential X E S.subtype x)
    obtain ⟨c,hc,ci,_⟩ :=
      quotient_ray X E S W hπ hs h hinv hi hJ hm g x f h0 ha ht hd
    exact ⟨c,hc.trans (congrArg (fun y : W =>
      (⟨QuotientGroup.mk g,y⟩ : TangentBundle 𝓘(ℝ,W) (G ⧸ S))) hx),ci⟩
  · refine npc_of_horizontal X E S W hπ hs h hinv hi hJ hm
      (metricInChart_smooth hm) ?_
    exact fun g x y => (hn g x y).2.1

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end
