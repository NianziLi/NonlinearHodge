import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactFormTangent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactFormMaximality
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanGeodesicRays
noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open NzLean.Algebra.RealFormDifferentialExtension (differential coordMap unitCoord)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank (rightTangent compactLie)
namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]

open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

private theorem compactQuotientT2 {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K] : T2Space (G ⧸ K) := by
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hp : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ K) :=
    QuotientGroup.isOpenQuotientMap_mk
  rw [t2_iff_isClosed_diagonal,← (hp.prodMap hp).isQuotientMap.isCoinducing.isClosed_preimage]
  have he : Prod.map (QuotientGroup.mk : G → G ⧸ K) (QuotientGroup.mk : G → G ⧸ K)
      ⁻¹' (Set.diagonal (G ⧸ K)) =
      (fun z : G × G => z.1⁻¹ * z.2) ⁻¹' (K : Set G) := by
    ext z
    exact QuotientGroup.eq
  rw [he]
  exact hc.isClosed.preimage (continuous_fst.inv.mul continuous_snd)

/-- Connectedness suffices for surjectivity. The proof only uses lifting of
paths for the exponential, so no simple connectivity is needed here. -/
lemma exp_surjective {W M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace M] [ChartedSpace W M]
    [ConnectedSpace M] [T2Space M] [IsManifold 𝓘(ℝ,W) ∞ M]
    {h : M → W →L[ℝ] W →L[ℝ] ℝ} (C : GeodesicallyComplete h) (hn : NPC h) (p : M) :
    Function.Surjective (C.exp p) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace W M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  intro y
  let q := PathConnectedSpace.somePath (C.exp p 0) y
  obtain ⟨c,_,_,he⟩ := (C.radial_lifts hn p).lift (C.local_exp hn p) q.continuous q.source.symm
  exact ⟨c 1,(congrFun he 1).trans q.target⟩

/-- The polar representatives of the quotient arise from its complete
geodesics. Compactness and the real form splitting imply maximality.
The Cartan quotient theorem then gives simple connectivity. -/
theorem compactRealFormSimplyConnected (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [LieGroup 𝓘(ℂ,E) ∞ G]
    (hG : IsComplexReductive E G) (L : Subgroup G) (hc : IsCompact (L : Set G))
    [ChartedSpace X L] [LieGroup 𝓘(ℝ,X) ∞ L]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E L.subtype z.1 + Complex.I • differential X E L.subtype z.2))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G ⧸ L)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ L)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ L))
    (hs : SmoothQuotientSections E L W)
    (h : (G ⧸ L) → W →L[ℝ] W →L[ℝ] ℝ)
    (hinv : ∀ (b : G) (q : G ⧸ L) (v w : W),
        h (b • q)
          (chartDifferential W W (fun p : G ⧸ L => b • p) q v)
          (chartDifferential W W (fun p : G ⧸ L => b • p) q w) = h q v w)
    (hJ : ∀ g : G, Function.Bijective (translatedFrame X E L W g))
    (hm : IsSmoothRiemannianMetric W h)
    (C : GeodesicallyComplete h) (hn : NPC h) :
    SimplyConnectedSpace (G ⧸ L) := by
  let o : G ⧸ L := QuotientGroup.mk (1:G)
  have : CompactSpace L := isCompact_iff_compactSpace.mp hc
  have : T2Space (G ⧸ L) := compactQuotientT2 L
  have : ConnectedSpace (G ⧸ L) :=
    Function.Surjective.connectedSpace QuotientGroup.mk_surjective hπ.continuous
  have : T2Space (TangentBundle 𝓘(ℝ,W) (G ⧸ L)) := tmHausdorff
  have hr : Function.Surjective (quotientFrame X E L W 1) := by
    rw [quotientFrame_eq_translatedFrame X E L W hπ hs]
    exact (hJ 1).surjective
  have hL : IsMaximalCompact L := by
    apply maximalCompact_of_polar hG L hc
    intro z
    obtain ⟨v,hv⟩ := exp_surjective C hn o (QuotientGroup.mk z)
    obtain ⟨x,rfl⟩ := hr v
    obtain ⟨f,h0,ha,ht,hd,hg⟩ := canonicalLine hG (Complex.I • differential X E L.subtype x)
    obtain ⟨c,cz,ci,ce⟩ := quotient_ray X E L W hπ hs h hinv hi hJ hm 1 x f h0 ha ht hd
    refine ⟨_,inclusion_mem X hG L hc hi x,f 1,hg,?_⟩
    let v := quotientFrame X E L W 1 x
    let b := GeodesicallyComplete.init o v
    have hvf := (contMDiff_geodesicSpray h hn.symm hn.pos hn.smooth).of_le
      (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hc' := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      hvf ci (C.integral b) (cz.trans (C.start b).symm)
    have he := ce 1
    rw [one_mul] at he
    exact he.symm.trans ((congrArg (fun u : TangentBundle 𝓘(ℝ,W) (G ⧸ L) => u.1)
      (congrFun hc' 1)).trans hv)
  have hspan := compactSpans_of_realForm X hG L hc hi hsplit
  have htop : IsClosed ((⊤ : Subgroup L) : Set L) := isClosed_univ
  exact simplyConnected_of_cartan L
    (((cartanCosetDiffeomorphisms_iff_spanning hG L hL).mp hspan).1 ⊤ htop)

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end
