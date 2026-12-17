import ComplexFiberBundle.Geometry.HodgeVariation.GraphIntrinsic
import ComplexFiberBundle.Geometry.HodgeVariation.PeriodOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.RankOneHitchinTwist

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)

open NzLean.HolomorphicConnections.PolygonEdgePresentation

/-- Recognition of the actual Hodge polarization in this frame. -/
def SurfaceForm (Q : RealForm k) : Prop :=
  Polarized.Compatible Q (m.rePart s) (m.imPart s) ∧
  ∃ (U Γ : Type) (_ : TopologicalSpace U) (_ : Group Γ) (_ : MulAction Γ U)
    (_ : SimplyConnectedSpace U)
    (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ) (u : Fin (k+k) → Γ → ℝ),
    m.IsCupForm M u Q ∧ m.SurfacePeriods s hs U Γ u

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X] [∀ t, ConnectedSpace (CurveFiber f t)]
    (L : HolomorphicComparison.{0,0,0} f)

/-- The overlap is the integral logarithmic transition on a neighborhood.
On each point it acts on the actual Higgs coordinate pair, and carries
the polarizations and all reconstruction identities into each other. -/
def Agreement : Prop :=
  let T := m.overlap n s hs ht
  (∀ᶠ y in 𝓝 s, ∀ h : y ∈ m.dom, ∀ h' : y ∈ n.dom,
    ∀ v, n.singular y h' (logFrame T v) = m.singular y h v) ∧
  (∀ v, (∃ b, logFrame T v = intCoords b) ↔ ∃ b, v = intCoords b) ∧
  (∀ v, n.flatPoint s ht L (logFrame T v) = m.flatPoint s hs L v) ∧
  (∀ x, m.dolTransition n s hs ht L (m.higgsPoint s hs surj dim x) =
    n.higgsPoint s ht surj dim x) ∧
  (∀ v, m.dolTransition n s hs ht L (Quotient.mk (dolSetoid (m.π s)) v) =
      Quotient.mk (dolSetoid (n.π s))
        (dolFrame (m.rePart s) (m.imPart s) (n.rePart s) (n.imPart s) T v)) ∧
  ∀ Q Q', m.SurfaceForm s hs Q → n.SurfaceForm s ht Q' →
    (∀ x y, Q' (T x) (T y) = Q x y) ∧
    OverlapLaw (m.chartPeriod s) (n.chartPeriod s) (center E s) (m.imPart s)
      (n.imPart s) T Q Q'

theorem agreement : m.Agreement n s hs ht surj dim L := by
  refine ⟨m.overlap_near n s hs ht,m.overlap_integer n s hs ht,m.overlap_flat n s hs ht L,
    m.dolTransition_higgs n s hs ht L surj dim,m.dolTransition_apply n s hs ht L,?_⟩
  rintro Q Q' ⟨ha,U,Γ,tg,ag,dg,sg,M,u,hm,hp⟩ ⟨hb,V,Λ,tl,al,dl,sl,N,v,hn,hq⟩
  have he := m.overlap_cup n s hs ht L M N u v Q Q' hm hn hp hq ha hb
  refine ⟨he,overlap_law _ _ _ _ _ _ _ _ (m.chart_hol s hs) (n.chart_hol s ht)
    ?_ ?_ (m.overlap_J n s hs ht) he⟩
  · rw [m.chart_eq,m.im_val s hs]
  · rw [n.chart_eq,n.im_val s ht]
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-!
A chart-independent form of rank-one reconstruction. An intrinsic Higgs
point is represented by an actual Higgs germ. Equality may be checked in
any one marking. Both reconstruction identities and the metric agree on
overlaps for every choice of real and integral period bases.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open ScalarHiggs
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]


def RankOneIntrinsicTwist : Prop :=
  RankOneHitchinTwist (hf := hf) (family := family) surj dim ∧
  ∀ L : HolomorphicComparison.{0,0,0} f, ∃ hc : ∀ r, ConnectedSpace (CurveFiber f r),
    letI := hc
    ∀ s : S,
      (∃! F : HiggsValueSpace (hf := hf) (family := family) surj dim s ≃ FlatFiber f s,
        ∀ {j : ℕ} (n : LocalGraph hf family j) (hn : s ∈ n.dom) (x : HiggsGerm hf family s),
        n.flatDol s hn L (F (germValue surj dim s x)) = n.higgsPoint s hn surj dim x) ∧
      (∀ {j : ℕ} (n : LocalGraph hf family j) (hn : s ∈ n.dom) (x y : HiggsGerm hf family s),
        germValue surj dim s x = germValue surj dim s y ↔
          n.higgsPoint s hn surj dim x = n.higgsPoint s hn surj dim y) ∧
      ∀ {j : ℕ} (m n : LocalGraph hf family j) (hs : s ∈ m.dom) (ht : s ∈ n.dom),
        m.Agreement n s hs ht surj dim L

theorem rankOneIntrinsicTwist
    (genus : ∀ s : S, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f s) g) :
    RankOneIntrinsicTwist (hf := hf) (family := family) surj dim := by
  refine ⟨rankOneHitchinTwist surj dim genus,fun L => ?_⟩
  choose g _ h using genus
  let hc : ∀ r, ConnectedSpace (CurveFiber f r) := fun r => (h r).1
  let _ := hc
  refine ⟨hc,fun s => ?_⟩
  obtain ⟨k,m,hs⟩ := graph_exists (hf := hf) (family := family) surj dim s
  obtain ⟨F,hF⟩ := LocalGraph.global_point surj dim s m hs L (h s)
  refine ⟨⟨F,hF,?_⟩,fun n hn => LocalGraph.germValue_eq surj dim s n hn L (h s),
    fun a b ha hb => a.agreement b s ha hb surj dim L⟩
  intro G hG
  apply Equiv.ext
  intro p
  induction p using Quotient.inductionOn with
  | h x =>
    apply (m.flatDol s hs L).injective
    exact (hG m hs x).trans (hF m hs x).symm

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
