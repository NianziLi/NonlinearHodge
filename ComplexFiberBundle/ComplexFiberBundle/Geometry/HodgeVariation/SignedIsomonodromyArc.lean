import ComplexFiberBundle.Geometry.HodgeVariation.GaussManinVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.SignedCharacterDifferential
noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic


open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation
open Filter


open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {R : Coord C.D.dim → Coord C.D.dim}

/-- Along an actual constant-character section, the connection
on the surface determined by the marking represents the same flat
class, independently of all choices of the pointwise frames. -/
def ReadsArc (R : Coord C.D.dim → Coord C.D.dim) (μ : Coord (A.baseDimension r))
    (F : ℝ → Transport (CurveFiber f s) G) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : C.D.Pts) (hv : (H (C.c v)).val.val.1 ∈ N.domain),
    v.val = k.arc R μ t ∧
    ∃ a : Connection (LieCharts.ofComplex e L) (CurveFiber f s),
      Quot.mk (Gauge _ _) a = markedClass N (H (C.c v)).val hv ∧ actualTransport a = F t

theorem reads_fixed {μ : Coord (A.baseDimension r)} {F : ℝ → Transport (CurveFiber f s) G}
    (h : k.Retracts R) (hf : k.ReadsArc R μ F) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ a₀ : Connection (LieCharts.ofComplex e L) (CurveFiber f s),
      Quot.mk (Gauge _ _) a₀ = markedClass N (H (C.c a)).val k.mem ∧ actualTransport a₀ = F t := by
  have ht : Tendsto (fun t : ℝ => a.val + t • k.horizontalMap μ) (𝓝 0) (𝓝 a.val) := by
    have h₀ : Continuous (fun t : ℝ => a.val + t • k.horizontalMap μ) := by fun_prop
    simpa using h₀.tendsto 0
  filter_upwards [ht.eventually h.2.2,hf] with t he hq
  obtain ⟨_,v,_,hv,_,ev,eq⟩ := he
  obtain ⟨w,hw,ew,q,hq,ha⟩ := hq
  have evw : w = v := Subtype.ext (ew.trans ev.symm)
  subst w
  refine ⟨q,hq.trans ?_,ha⟩
  erw [markedClass_eq,markedClass_eq]
  have h₁ := congrArg Prod.snd eq
  exact congrArg flatValue h₁


theorem constant_frames {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R)
    (μ : Coord (A.baseDimension r))
    {a₀ : Connection (LieCharts.ofComplex e L) (CurveFiber f s)}
    (ha : Quot.mk (Gauge _ _) a₀ = markedClass N (H (C.c a)).val k.mem) :
    k.ReadsArc R μ (fun _ => actualTransport a₀) := by
  have ht : Tendsto (fun t : ℝ => a.val + t • k.horizontalMap μ) (𝓝 0) (𝓝 a.val) := by
    have h₀ : Continuous (fun t : ℝ => a.val + t • k.horizontalMap μ) := by fun_prop
    simpa using h₀.tendsto 0
  filter_upwards [ht.eventually h.2.2] with t he
  obtain ⟨_,v,_,hv,_,ev,eq⟩ := he
  refine ⟨v,hv,ev,a₀,ha.trans ?_,rfl⟩
  erw [markedClass_eq,markedClass_eq]
  exact congrArg flatValue (congrArg Prod.snd eq).symm

variable {ι : Type*} {j : CurveAtlas (CurveFiber f s) ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {p : CurveFiber f s} {κ : Type*} {𝒜 : ParallelCover (CurveFiber f s) p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G} {M₀ : HitchinConnection P D₀}
  {F : ℝ → Transport (CurveFiber f s) G}
  [IsSemisimple ℂ 𝔤] [ConnectedSpace G]
  [T2Space (CurveFiber f s)] [CompactSpace (CurveFiber f s)] [ConnectedSpace (CurveFiber f s)]

theorem signed_arc (h : k.Retracts R)
    (μ : Coord (A.baseDimension r)) (hf : k.ReadsArc R μ F)
    (E : Frames V 𝒜 (F 0) (ofHitchin (oppositeConnection M₀)))
    (W : HiggsCurve V 𝒜 F) {R₀ : ReducedSurface V 𝒜 (F 0) K} (T : JointTriple R₀)
    (hc : W.HitchinThrough R₀)
    (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (ht : R₀.Semiharmonic T.fields) (he : R₀.orbit T = R₀.centerCurve.jointClass W.components) :
    HasDerivAt (k.arc R μ) (k.horizontalMap μ) 0 ∧
    ∀ Z : AutomorphismField V 𝒜 (F 0), W.Moves Z T.fields W.components →
      ∀ (H : MetricJet.Germ (oppositeData P)) (w : semiharmonicTriples P),
        MetricJet.Matched E W T Z H (oppositeTriple w) →
          signedDifferential M₀ (tangentClass M₀ w) = 0 := by
  let Y := {t : ℝ | ∃ a₀ : Connection (LieCharts.ofComplex e L) (CurveFiber f s),
      Quot.mk (Gauge _ _) a₀ = markedClass N (H (C.c a)).val k.mem ∧ actualTransport a₀ = F t}
  have hy : Y ∈ 𝓝 (0:ℝ) := k.reads_fixed h hf
  have hF : InFlatClass (markedClass N (H (C.c a)).val k.mem) (U ∩ Y) F :=
    fun _ ht => ht.2
  exact ⟨(k.arc_derivative h μ).2.2,
    (signed_flat_family E W T hc (U ∩ Y) (inter_mem hu hy)
      (fun γ t ht => hreg γ t ht.1) hF ht he).2.2⟩

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
