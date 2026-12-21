import Batteries.Tactic.OpenPrivate
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantCompactFormTopology
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanInvolution
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactFormComparison
import NonlinearBKNMorphism.Analysis.HarmonicMaps.SymmetricQuotientDescent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HarmonicOrbitDescent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTensionInSheets
import NonlinearBKNMorphism.Analysis.HarmonicMaps.RemodelHarmonicTarget
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceMetric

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

open private compactQuotientT2 from NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantCompactFormTopology

/-- Scale the polar direction of g to zero while preserving its compact
factor. For the full compact subgroup the residual quotient is a point. -/
theorem cartanContraction (hG : IsComplexReductive E G) (L : Subgroup G)
    (h : HasCartanCosetDiffeomorphism E L ⊤) :
    ∃ H : G × unitInterval → G, Continuous H ∧ (∀ g, H (g,0) = g) ∧
      (∀ g, H (g,1) ∈ L) ∧ ∀ g ∈ L, ∀ t, H (g,t) = g := by
  obtain ⟨D,V,W,U,a,b,c,_,_,_,_,_,_,_,hp,_,_,f,_,hf,j,hj,hl,hr⟩ := h
  let := a
  let := b
  let := c
  have : Subsingleton (L ⧸ (⊤ : Subgroup L)) := QuotientGroup.subsingleton_iff.mpr rfl
  let N := (⊤ : Subgroup L).map L.subtype
  have hn : N = L := by
    ext y
    exact ⟨fun ⟨z,_,hz⟩ => hz ▸ z.property,fun hy => ⟨⟨y,hy⟩,trivial,rfl⟩⟩
  let p : G → G ⧸ N := QuotientGroup.mk
  let X : G → D := fun g => (j (p g)).1
  have hx : Continuous X := hj.continuous.fst.comp hp.continuous
  let Y : G → E := fun g => Complex.I • (X g : E)
  have hy : Continuous Y := continuous_const.smul (continuous_subtype_val.comp hx)
  obtain ⟨e,graph,_,hol⟩ := cartanExpChart hG
  have hf' (z : D) : f (z, QuotientGroup.mk 1) = p (e.exp (Complex.I • (z : E))) := by
    have h₀ := hf z 1 (e.exp (Complex.I • (z : E))) ((graph _ _).mpr rfl)
    rw [Subgroup.coe_one,mul_one] at h₀
    exact h₀
  have hpolar (g : G) : p (e.exp (Y g)) = p g := by
    change p (e.exp (Complex.I • (X g : E))) = p g
    rw [← hf', show (X g,(QuotientGroup.mk 1 : L ⧸ (⊤ : Subgroup L))) = j (p g) from
      Prod.ext rfl (Subsingleton.elim _ _)]
    exact hr (p g)
  have hzero (g : G) (hg : g ∈ L) : Y g = 0 := by
    have hg' : p 1 = p g := QuotientGroup.eq.mpr (by rw [hn,inv_one,one_mul]; exact hg)
    have h₀ := hf' (0 : D)
    rw [Submodule.coe_zero,smul_zero,e.exp_zero,hg'] at h₀
    have hX : X g = 0 := by
      unfold X
      rw [← h₀]
      exact congrArg Prod.fst (hl (0,QuotientGroup.mk 1))
    simp [Y,hX]
  let H := fun z : G × unitInterval => (e.exp ((z.2 : ℝ) • Y z.1))⁻¹ * z.1
  refine ⟨H,?_,?_,?_,?_⟩
  · exact (hol.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).smul (hy.comp continuous_fst))).inv.mul
        continuous_fst
  · intro g
    simp [H,e.exp_zero]
  · intro g
    have hm : (e.exp (Y g))⁻¹ * g ∈ N := QuotientGroup.eq.mp (hpolar g)
    simpa [H,hn] using hm
  · intro g hg t
    simp [H,hzero g hg,e.exp_zero]

omit [IsManifold 𝓘(ℂ,E) ∞ G] in
/-- A strong deformation retraction onto the given compact real form. -/
theorem compactRealFormContraction (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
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
    ∃ H : G × unitInterval → G, Continuous H ∧ (∀ g, H (g,0) = g) ∧
      (∀ g, H (g,1) ∈ L) ∧ ∀ g ∈ L, ∀ t, H (g,t) = g := by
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
  exact cartanContraction hG L
    (((cartanCosetDiffeomorphisms_iff_spanning hG L hL).mp hspan).1 ⊤ htop)

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end


noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical InSheets flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513
  (metricOrbit metricStabilizer MetricInFrames fiberwiseKahlerOrbitEquivalence)
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Analysis.HarmonicMaps

open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6

universe u

/-- For the actual suspension pullback, the heat-flow trace equation and
the symmetric quotient geometry imply the harmonic condition of §5. -/
theorem harmonicOnLiftedMetric
    (S G : ComplexManifold.{u}) [InnerProductSpace ℝ S.model]
    [IsScalarTower ℝ ℂ S.model] [FiniteDimensional ℝ S.model]
    [NormedSpace ℝ G.model] [Group G.carrier]
    {D : Type u} [TopologicalSpace D]
    (π : D → S.carrier) (hp : IsCoveringMap π)
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (K : Subgroup G.carrier)
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G.carrier ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G.carrier ⧸ K)]
    (m : (G.carrier ⧸ K) → Bil W) (hm : IsSmoothRiemannianMetric W m)
    (hg : symmetricQuotientGeometry G (QuotientGroup.mk : G.carrier → G.carrier ⧸ K) m)
    (h : D → G.carrier ⧸ K) :
    letI : ChartedSpace S.model D := Suspension.liftedChartedSpace (S := S) hp.isLocalHomeomorph
    letI := LiftedSource.realManifold (S := S) hp
    let hbase := LiftedSource.metric_smooth (S := S) hp ωS.property
    ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ h →
    (∀ d, metricTension hbase m h d = 0) →
    harmonicOnQuotient S G π ωS.val K h := by
  let : ChartedSpace S.model D := Suspension.liftedChartedSpace (S := S) hp.isLocalHomeomorph
  let := LiftedSource.realManifold (S := S) hp
  intro hbase hs ht
  apply harmonicOnQuotient_of_finite_model S G π ωS.val K h m hg
  exact harmonicInSheets_of_metricTension S hp.continuous
    (LiftedSource.chart_eq (S := S) hp) hbase (fun _ _ _ => rfl) hm hs ht

/-- The quotient metric supplied to the heat equation is on the
symmetric space of Definition 5.15, using the original quotient map. -/
theorem quotientHeatGeometry
    (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model] [Group G.carrier] [IsTopologicalGroup G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [T2Space G.carrier]
    [SecondCountableTopology G.carrier] [ConnectedSpace G.carrier]
    (hG : IsComplexReductive G.model G.carrier)
    (K : Subgroup G.carrier) (h514 : reductiveWithCompactRealForm G K)
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G.carrier ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G.carrier ⧸ K)]
    (hp : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G.carrier → G.carrier ⧸ K))
    (hs : SmoothQuotientSections G.model K W)
    (m : (G.carrier ⧸ K) → Bil W) (hm : IsSmoothRiemannianMetric W m)
    (hinv : ∀ (b : G.carrier) (q : G.carrier ⧸ K) (v w : W),
      m (b • q) (chartDifferential W W (fun p : G.carrier ⧸ K => b • p) q v)
        (chartDifferential W W (fun p : G.carrier ⧸ K => b • p) q w) = m q v w)
    (hc : Hadamard.GeodesicallyComplete m) (hn : Hadamard.NPC m) :
    symmetricQuotientGeometry G (QuotientGroup.mk : G.carrier → G.carrier ⧸ K) m := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : CompactSpace K := isCompact_iff_compactSpace.mp h514.2.1
  obtain ⟨X,a,b,hi,hsplit⟩ := compactForm_of_reductive G K hG h514
  let := a
  let := b
  have hJ (g : G.carrier) : Function.Bijective (translatedFrame X G.model K W g) := by
    rw [← quotientFrame_eq_translatedFrame X G.model K W hp hs]
    exact quotientFrame_bijective X G.model K W hi hsplit hp hs g
  obtain ⟨H,hH,h0,hEnd,hK⟩ :=
    compactRealFormContraction X hG K h514.2.1 hi hsplit W hp hs m hinv hJ hm hc hn
  obtain ⟨σ,hσ,hin,hk,hneg⟩ := compactRealFormInvolution X hG K hi hsplit H hH h0 hEnd hK
  have : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := cartanRealLieGroup hG
  exact symmetricQuotientGeometry_of_involution G X K hi hsplit W hp hs m hinv hm σ hσ hin hk hneg

variable (S G Y : ComplexManifold.{u})
    [InnerProductSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model] [FiniteDimensional ℝ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [IsTopologicalGroup G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
       (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)) ∧
      (∃ d₀ : D, π d₀ = s₀ ∧
        ∀ (c : Path s₀ s₀) (d : D),
          (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
            d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))

variable
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (h514 : reductiveWithCompactRealForm G (metricStabilizer hol ωY.val))

local notation "K₀" => metricStabilizer hol ωY.val

/-- The descent implication of Theorem 5.16 with the heat-flow tension
of the lifted Kähler metric. We retain the same map h, the same group
and the same suspension throughout the comparison. -/
theorem equivariantHarmonicDescent
    (hG : IsComplexReductive G.model G.carrier)
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G.carrier ⧸ K₀)] [IsManifold 𝓘(ℝ,W) ∞ (G.carrier ⧸ K₀)]
    (hp : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G.carrier → G.carrier ⧸ K₀))
    (hs : SmoothQuotientSections G.model K₀ W)
    (m : (G.carrier ⧸ K₀) → Bil W) (hm : IsSmoothRiemannianMetric W m)
    (hinv : ∀ (b : G.carrier) (q : G.carrier ⧸ K₀) (v w : W),
      m (b • q) (chartDifferential W W (fun p : G.carrier ⧸ K₀ => b • p) q v)
        (chartDifferential W W (fun p : G.carrier ⧸ K₀ => b • p) q w) = m q v w)
    (hc : Hadamard.GeodesicallyComplete m) (hn : Hadamard.NPC m)
    (h : D → G.carrier ⧸ K₀)
    (he : ∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d) :
    letI : ChartedSpace S.model D :=
      Suspension.liftedChartedSpace (S := S) cover.1.isLocalHomeomorph
    letI := LiftedSource.realManifold (S := S) cover.1
    let hbase := LiftedSource.metric_smooth (S := S) cover.1 ωS.property
    ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ h →
    (∀ d, metricTension hbase m h d = 0) →
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    harmonicOnQuotient S G π ωS.val K₀ h ∧
    ∃ ωXS : {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η},
      IsGHarmonic S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS ∧
      MetricInFrames ρ C ωY.val ωXS.val ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g := by
  intro hbase hsm ht C
  have hg := quotientHeatGeometry G hG K₀ h514 W hp hs m hm hinv hc hn
  have hh := harmonicOnLiftedMetric S G π cover.1 ωS K₀ W m hm hg h hsm ht
  exact ⟨hh,harmonicOrbitDescent S G Y hol s₀ ρ π cover deck ωS ωY h514 h he hh⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
end
