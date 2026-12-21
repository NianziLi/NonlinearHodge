import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantHarmonicDescent

/-!
# The compact real form in the equivariant harmonic map theorem

Assumption 5.14 uses the compact real form of the stabilizer. The reductive
group is given by its finite central quotient, as in the definition of
reductivity in the paper. We derive the symmetric target and the metric
descent using just these hypotheses. The condition on the descended form
agrees by reflexivity with Definition 5.15 whenever the latter's linear
representation parameter is supplied.
-/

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
open NzLean.NonlinearHarmonicMetrics.Corollary513 (inversePullAction)
open Set

open ComplexFiberBundle.Algebra.LieGroups
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace NzLean.NonlinearHarmonicMetrics.Definition515

/-- Compactness and the real Lie algebra splitting for the specified
subgroup K, using the same smooth curve velocities as Definition 5.15. -/
def CompactRealFormVelocity (G : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [Group G.carrier] (K : Subgroup G.carrier) : Prop :=
  IsCompact (K : Set G.carrier) ∧
  ∀ v : G.model, ∃! xy : G.model × G.model,
    subgroupVelocity G K xy.1 ∧ subgroupVelocity G K xy.2 ∧
    v = xy.1 + Complex.I • xy.2

theorem reductiveWithCompactRealForm.velocity
    {G : ComplexManifold.{u}} [NormedSpace ℝ G.model] [Group G.carrier]
    {K : Subgroup G.carrier} (h : reductiveWithCompactRealForm G K) :
    CompactRealFormVelocity G K := h.2

namespace CompactFormComparison

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [Group G.carrier]
    (K : Subgroup G.carrier) [ChartedSpace X K]

theorem split_of_velocity [IsManifold 𝓘(ℝ,X) ∞ K]
    (hK : CompactRealFormVelocity G K)
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (L : G.carrier → X) (hL : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ L 1)
    (he : ∀ k : K, L k.val = chartAt X (1 : K) k) :
    Function.Bijective (fun z : X × X => differential X G.model K.subtype z.1 +
      Complex.I • differential X G.model K.subtype z.2) := by
  obtain ⟨hin,honto⟩ := velocity_range G K hi L hL he
  let T := differential X G.model K.subtype
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ hab
    have eq : (T a,T b) = (T c,T d) :=
      (hK.2 (T a + Complex.I • T b)).unique
        ⟨velocity G K hi a, velocity G K hi b, rfl⟩
        ⟨velocity G K hi c, velocity G K hi d, hab⟩
    exact Prod.ext (hin (congrArg Prod.fst eq)) (hin (congrArg Prod.snd eq))
  · intro v
    obtain ⟨⟨a,b⟩,⟨ha,hb,heq⟩,_⟩ := hK.2 v
    obtain ⟨a',ea⟩ := honto _ ha
    obtain ⟨b',eb⟩ := honto _ hb
    exact ⟨(a',b'), (congrArg₂ (fun u w => u + Complex.I • w) ea eb).trans heq.symm⟩

end CompactFormComparison

/-- The compact subgroup in Definition 5.15 has a Lie atlas for its
subspace topology. With these charts the direct sum condition on velocities
is exactly the bijectivity required for the homogeneous target. -/
theorem compactForm_of_velocity (G : ComplexManifold.{u}) [NormedSpace ℝ G.model]
    [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model] [Group G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier] [ConnectedSpace G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (hG : IsComplexReductive G.model G.carrier)
    (hK : CompactRealFormVelocity G K) :
    ∃ (X : Submodule ℝ G.model) (a : ChartedSpace X K),
      letI := a
      ∃ b : LieGroup 𝓘(ℝ,X) ∞ K,
        letI := b
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype ∧
          Function.Bijective (fun z : X × X => differential X G.model K.subtype z.1 +
            Complex.I • differential X G.model K.subtype z.2) := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := cartanRealLieGroup hG
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨W,X,⟨A⟩⟩ := CosetDescent.exists_cosetBox (E := G.model) K
  let a := A.subgroupCharts
  have b : LieGroup 𝓘(ℝ,X) ∞ K := A.subgroup_lieGroup
  have hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype := A.smooth_subtype
  let c := A.chart (A.w₀,A.v₀) * ((↑(1 : K) : G.carrier)⁻¹)
  let L : G.carrier → X := fun g => (A.chart.symm (c * g)).2
  have he (k : K) : L k.val = chartAt X (1 : K) k := rfl
  have hp : c * 1 ∈ A.patch := by
    simp only [c,Subgroup.coe_one,inv_one,mul_one]
    exact A.in_patch A.hw₀ A.hv₀
  have hm : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ (fun g : G.carrier => c * g) 1 :=
    contMDiffAt_const.mul contMDiffAt_id
  have hs : ContMDiff 𝓘(ℝ,W × X) 𝓘(ℝ,X) ∞ (fun p : W × X => p.2) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have hL : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ L 1 :=
    (hs _).comp 1 ((A.smooth_symm_patch hp).comp 1 hm)
  exact ⟨X,a,b,hi,CompactFormComparison.split_of_velocity G K hK hi L hL he⟩

end NzLean.NonlinearHarmonicMetrics.Definition515

section Suspension

variable (S G Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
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

namespace NzLean.NonlinearHarmonicMetrics.Definition515

/-- Definition 5.15 as a condition on a metric. It uses the actual
equivalence of Corollary 5.13 and checks the quotient tension. -/
def IsGHarmonicIntrinsic
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (ωXS :
      let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
      {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η}) : Prop :=
  let correspondence := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
  let q := Classical.choose correspondence.1
  let e := Classical.choose (ExistsUnique.exists correspondence.2.2.2.2)
  ∃ h, (e.symm h).val = ωXS.val ∧
    harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val)
      (fun d : D => q.symm (h.val d))

/-- No change to the orbit map or the harmonicity predicate. -/
theorem isGHarmonicIntrinsic_eq
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (h514 : reductiveWithCompactRealForm G (metricStabilizer hol ωY.val))
    (ωXS :
      let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
      {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η}) :
    IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY ωXS =
      IsGHarmonic S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS := rfl

end NzLean.NonlinearHarmonicMetrics.Definition515

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})

/-- The metric assertion in Theorem 5.16. The point of the orbit
determines the descended metric in each flat frame. Its unitary principal
frames are precisely the representatives of the given coset. -/
theorem harmonicOrbitDescentIntrinsic
    (h : D → G.carrier ⧸ metricStabilizer hol ωY.val)
    (he : ∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d)
    (hh : harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val) h) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    ∃ ωXS : {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η},
      IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY ωXS ∧
      MetricInFrames ρ C ωY.val ωXS.val ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g := by
  intro C
  let corr := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
  let q := Classical.choose corr.1
  have hq : ∀ g : G.carrier, (q (QuotientGroup.mk g)).val =
      pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y) := Classical.choose_spec corr.1
  let e := Classical.choose (ExistsUnique.exists corr.2.2.2.2)
  have hE := Classical.choose_spec (ExistsUnique.exists corr.2.2.2.2)
  have sm := harmonicOrbitInSheets S G Y hol π cover.1 ωS.val ωY
    (metricStabilizer hol ωY.val) h hh (fun x => (q x).val) hq
  have eqv (γ : FundamentalGroup S.carrier s₀) (d : D) :
      (q (h (γ • d))).val = pullTwo (q (h d)).val
        (fun y : Y.carrier => (ρ γ)⁻¹ • y) := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    rw [he, ← hg]
    change (q (QuotientGroup.mk (ρ γ * g))).val = _
    rw [hq,hq]
    exact (inversePullAction hol).mul_smul (ρ γ) g ωY.val
  let H : {f : D → ↥(metricOrbit hol ωY.val) //
      InSheets S.model π (fun d => (f d).val) ∧
      ∀ (γ : FundamentalGroup S.carrier s₀) (d : D),
        (f (γ • d)).val = pullTwo (f d).val
          (fun y : Y.carrier => (ρ γ)⁻¹ • y)} := ⟨fun d => q (h d),sm,eqv⟩
  let η := e.symm H
  refine ⟨⟨η.val,η.property.1,η.property.2.1⟩, ?_, (corr.2.2.2.1 η).1, ?_, ?_⟩
  · refine ⟨H,rfl,?_⟩
    change harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val)
      (fun d => q.symm (q (h d)))
    simpa only [Equiv.symm_apply_apply] using hh
  · intro d g hd
    refine (hE.2.1 H d).trans ?_
    change (q (h d)).val = _
    rw [hd,hq]
  · intro d g
    exact (iff_of_eq (congrArg (fun f => f = ωY.val) (hE.2.2.1 H d g))).trans
      (principalOrbitFrame_iff G Y hol ωY.val q hq (h d) g)

end ComplexFiberBundle.Analysis.HarmonicMaps
end Suspension

namespace ComplexFiberBundle.Analysis.HarmonicMaps

open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic

/-- The quotient metric supplied to the heat equation is on the
symmetric space of Definition 5.15, using the original quotient map. -/
theorem quotientHeatGeometryIntrinsic
    (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model] [Group G.carrier] [IsTopologicalGroup G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [T2Space G.carrier]
    [SecondCountableTopology G.carrier] [ConnectedSpace G.carrier]
    (hG : IsComplexReductive G.model G.carrier)
    (K : Subgroup G.carrier) (hK : CompactRealFormVelocity G K)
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
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨X,a,b,hi,hsplit⟩ := compactForm_of_velocity G K hG hK
  let := a
  let := b
  have hJ (g : G.carrier) : Function.Bijective (translatedFrame X G.model K W g) := by
    rw [← quotientFrame_eq_translatedFrame X G.model K W hp hs]
    exact quotientFrame_bijective X G.model K W hi hsplit hp hs g
  obtain ⟨H,hH,h0,hEnd,hK⟩ :=
    compactRealFormContraction X hG K hK.1 hi hsplit W hp hs m hinv hJ hm hc hn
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
    (hK : CompactRealFormVelocity G (metricStabilizer hol ωY.val))

local notation "K₀" => metricStabilizer hol ωY.val

include hK in
/-- The descent implication of Theorem 5.16 with the heat-flow tension
of the lifted Kähler metric. We retain the same map h, the same group
and the same suspension throughout the comparison. -/
theorem equivariantHarmonicDescentIntrinsic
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
      IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY ωXS ∧
      MetricInFrames ρ C ωY.val ωXS.val ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g := by
  intro hbase hsm ht C
  have hg := quotientHeatGeometryIntrinsic G hG K₀ hK W hp hs m hm hinv hc hn
  have hh := harmonicOnLiftedMetric S G π cover.1 ωS K₀ W m hm hg h hsm ht
  exact ⟨hh,harmonicOrbitDescentIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY h he hh⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
end
