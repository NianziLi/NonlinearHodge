import ComplexFiberBundle.Geometry.Mabuchi.PolarizedOrbitMoments
import ComplexFiberBundle.Geometry.Mabuchi.OrbitRealForm
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open MeasureTheory InducedOrbit PotentialConnection
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
open private evaluationAtInverse realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {P : LieChart J E}

/-- Joint smoothness detects smooth plots in the orbit. The induced
connection is the ambient Mabuchi connection along every such plot.
Equivariant criticality is stated on arbitrary systems of sheets. -/
def GeodesicAndHarmonic (W : HolAction P n Y) (Ω : Forms n Y)
    (R : P.RealForm (W.stabilizer Ω)) : Prop :=
  (∀ (k : ℕ) (p : Rn k → J ⧸ W.stabilizer Ω) x,
    P.PlotAt p x ↔ ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ u v,
      ContDiffAt ℝ ∞ (fun a : Rn k × Coord n => formOrbit W Ω (p a.1) c a.2 u v) (x,z)) ∧
  IsMabuchiConnection Ω gradientAction ∧
  Function.Injective (formOrbit W Ω) ∧
  Set.range (formOrbit W Ω) = Set.range (W.orbit Ω) ∧
  Nonempty P.Exponential ∧
  ∃ I : Induced W Ω R,
    (∀ q, PotentialClass Ω (formOrbit W Ω q)) ∧
    (∀ g v, ∃! ξ : P.lie (W.stabilizer Ω),
      dProject R g (P.axisMap (W.stabilizer Ω) ξ) = v) ∧
    (∀ (D : P.Exponential) (g : J) (ξ : P.lie (W.stabilizer Ω)),
      let σ := cartanPath (W.stabilizer Ω) D g (P.axisMap (W.stabilizer Ω) ξ)
      σ 0 = project (W.stabilizer Ω) g ∧
      QuotientVelocity R σ (dProject R g (P.axisMap (W.stabilizer Ω) ξ)) ∧
      IsAffineGeodesic R I.m σ ∧ ∃ u, ParallelVelocity (formOrbit W Ω ∘ σ) u) ∧
    (∀ p : ℝ → J ⧸ W.stabilizer Ω, P.PlotAt p 0 →
      (OrbitAcceleration R I.m p 0 ↔ AmbientAcceleration (formOrbit W Ω ∘ p) 0) ∧
      (∃! b, OrbitAcceleration R I.m p b) ∧
      ∀ b, OrbitAcceleration R I.m p b →
        ∀ w, AmbientAcceleration (formOrbit W Ω ∘ p) w ↔ w = I.D (p 0) b) ∧
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
      (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
      (d : ℕ) (B : MetricAtlas d μ)
      (Γ : Type) [Group Γ] (U : Type) [TopologicalSpace U] [MulAction Γ U]
      (C : SheetCover B Γ U) (ρ : Γ →* J),
      (∀ f : U → J ⧸ W.stabilizer Ω, SmoothReduction C P f →
        (IntrinsicEquation C R I.m f ↔ MabuchiEquation C (formOrbit W Ω ∘ f))) ∧
      ∀ k : U → Forms n Y,
        ((∃ f : U → J ⧸ W.stabilizer Ω, k = formOrbit W Ω ∘ f ∧ SmoothReduction C P f ∧
          (∀ (a : Γ) x, f (a • x) = left (ρ a) (f x)) ∧ IntrinsicCritical C ρ R I.m f) ↔
          SmoothForms C k ∧ (∀ x, k x ∈ Set.range (W.orbit Ω)) ∧
            (∀ (a : Γ) x, k (a • x) = W.orbit (k x) (ρ a)) ∧ MabuchiCritical C ρ W Ω k)

theorem geodesicAndHarmonic [T2Space J] [ConnectedSpace J] [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ E] [ConnectedSpace Y] (W : HolAction P n Y)
    (ho : Kahler om) (R : P.RealForm (W.stabilizer om)) (M : MomentMap W om) :
    GeodesicAndHarmonic W om R := by
  obtain ⟨I⟩ := induced_exists ho R M
  refine ⟨fun _ p x => OrbitCharts.plotAt_iff_joint W ho R p x,gradientIsMabuchi om,
    injective_orbit W om,orbit_range W om,exponential_nonempty P,I,I.inClass,?_,?_,?_,?_⟩
  · intro g v
    obtain ⟨ξ,hξ⟩ := (axis_bijective R g).2 v
    exact ⟨ξ,hξ,fun ζ hζ => (axis_bijective R g).1 (hζ.trans hξ.symm)⟩
  · intro D g ξ
    have ht := path_initial R D g (P.axisMap (W.stabilizer om) ξ)
    exact ⟨ht.1,ht.2,translated_geodesics ho M I D g ξ⟩
  · intro p hp
    obtain ⟨b,hb⟩ := existence ho I hp
    refine ⟨zero_iff ho M I hp,⟨b,hb,fun b' hb' => orbit_unique ho M I hb' hb⟩,?_⟩
    intro a ha w
    have hw := identify_accelerations ho M I ha
    exact ⟨fun ht => ht.unique (I.inClass (p 0)).2.1 hw,fun he => he.symm ▸ hw⟩
  · intro S _ _ _ _ μ _ _ d B Γ _ U _ _ C ρ
    exact ⟨fun f hf => equation_iff ho M I hf,metric_iff ho M I C ρ⟩


/-- Choose a holomorphic Lie chart for the actual inverse action without
changing its underlying action or its stabilizer. -/
theorem holomorphicPolarizedChart (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ P : LieChart (identityManifold G).carrier G.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier ∧
      ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0 ∧
      ∃ W : HolAction P n Y, (∀ g, W.back g = A.act (Subtype.val g)⁻¹) ∧
        W.stabilizer om = identityIntersection G (polarizedStabilizer A om) ∧
        IsConnectedCompactForm (identityManifold G) (W.stabilizer om) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨Q,_,U,hu,hs,hf⟩ := closedPolarizedAction A ho hL hc
  obtain ⟨P,hp,hc'⟩ := centeredOrbitChart (identityManifold G)
  let W : HolAction P n Y := {
    back := U.back
    aut := U.aut
    one := U.one
    mul := U.mul
    embedding := U.embedding
    closed := U.closed
    joint := U.joint
    regular := fun c z hz => by
      rw [funext hu]
      have h := evaluationAtInverse A P hc' c z hz
      exact ⟨h.restrict_scalars ℝ,h.differentiableAt (by simp)⟩ }
  exact ⟨P,hp,hc',W,hu,hs,hf⟩


/-- For the group of polarized automorphisms the identity orbit of the
cscK metric is totally geodesic. In the same presentation equivariant
harmonicity on the quotient is equivalent to the Mabuchi equation on the
orbit. This assertion only concerns forms in that orbit. -/
theorem polarizedGeodesicOrbit [ConnectedSpace Y] (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (r : ℝ) (hc : ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ P : LieChart (identityManifold G).carrier G.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier ∧
      ∃ W : HolAction P n Y, (∀ g, W.back g = A.act (Subtype.val g)⁻¹) ∧
        W.stabilizer om = identityIntersection G (polarizedStabilizer A om) ∧
        IsConnectedCompactForm (identityManifold G) (W.stabilizer om) ∧
        (∀ k : polarizedStabilizer A om, k ∈ connectedComponent (1 : polarizedStabilizer A om) ↔
          (k : G.carrier) ∈ connectedComponent (1 : G.carrier)) ∧
        (∀ q (p : Patch n Y) x, x ∈ p.dom → CscK.scalar (formOrbit W om q p) x = r) ∧
        (∀ (η : Forms n Y) (h : H0 η om),
          letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
          IsClosedEmbedding (W.j h)) ∧
        (∃ p : OrbitPresentation W om, letI := p.charts; CompleteLengthMetric p.g) ∧
        Nonempty (MomentMap W om) ∧
        ∃ R : P.RealForm (W.stabilizer om), GeodesicAndHarmonic W om R := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier := realLie (identityManifold G)
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨P,hp,hp',W,hb,hs,hf⟩ := holomorphicPolarizedChart A ho hL ⟨r,hc⟩
  obtain ⟨D⟩ := exponential_nonempty P
  have hlift (g) : ∃ B, HolLift L (W.back g) B := by rw [hb]; exact A.lift _
  obtain ⟨M⟩ := polarizedOrbitMoments A ho hL W hlift D
  have R : P.RealForm (W.stabilizer om) :=
    orbitRealForm (identityManifold G) _ hf.2.1.1 hf.2.2.1 P hp hp'
  refine ⟨P,hp,W,hb,hs,hf,(polarizedIdentityRealForm A ho hL ⟨r,hc⟩).2.1,?_,
    fun _ h => W.j_isClosedEmbedding h,exists_completePresentation W ho hp,⟨M⟩,
    R,geodesicAndHarmonic W ho R M⟩
  intro q p x hx
  exact hc (move (W.back (rep q)) p) x hx


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
