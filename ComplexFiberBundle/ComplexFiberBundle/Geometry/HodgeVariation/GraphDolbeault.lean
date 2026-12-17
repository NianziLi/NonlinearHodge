import ComplexFiberBundle.Geometry.HodgeVariation.GraphAnalyticCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.GraphIntegralShifts
import ComplexFiberBundle.Geometry.PeriodMaps.CurveSourceAtlas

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
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000


open ScalarHiggs RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open TConnection ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
  {k : ℕ}

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)

/-- Representatives of the two holomorphic coordinate germs. -/
abbrev analyticPairs (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (r : S) (k : ℕ) :=
  {z : S → Two k // ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Two k) z y}

/-- The full local period relation, with one integral pair on a neighborhood. -/
def graphRel : Setoid (analyticPairs E r k) where
  r z w := ((fun y => (z.val y).2) =ᶠ[𝓝 r] fun y => (w.val y).2) ∧
    ∃ n : IntPair k, ∀ᶠ y in 𝓝 r, (w.val y).1 = (z.val y).1 + proj (m.π y) (intCoords n)
  iseqv := by
    refine ⟨fun z => ⟨EventuallyEq.rfl,0,?_⟩,?_,?_⟩
    · have h : intCoords (0 : IntPair k) = 0 := by ext <;> simp [intCoords]
      exact Eventually.of_forall fun y => by simp [h,proj]
    · rintro z w ⟨e,n,hn⟩
      refine ⟨e.symm,-n,?_⟩
      have h : intCoords (-n) = -intCoords n := by ext <;> simp [intCoords]
      filter_upwards [hn] with y hy
      rw [h,hy,show proj (m.π y) (-intCoords n) = -proj (m.π y) (intCoords n) by
        simp [proj,add_comm],add_neg_cancel_right]
    · rintro z w v ⟨e,n,hn⟩ ⟨e',n',hn'⟩
      refine ⟨e.trans e',n+n',?_⟩
      have h : intCoords (n+n') = intCoords n + intCoords n' := by ext <;> simp [intCoords]
      filter_upwards [hn,hn'] with y hy hy'
      rw [h,hy',hy,show proj (m.π y) (intCoords n + intCoords n') =
        proj (m.π y) (intCoords n) + proj (m.π y) (intCoords n') by simp [proj,add_add_add_comm],
        add_assoc]

abbrev DolOrbit := Quotient (m.graphRel r)

def dolCoordinates (b : fiberQuotient hf family r)
    (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) : analyticPairs E r k :=
  ⟨fun y => (m.abel r hr b y,m.field r hr u y),
    ((m.abel_hol r hr b).and (m.field_hol r hr u)).mono fun _ h => h.1.prodMk_space h.2⟩

def dolClass (b : fiberQuotient hf family r)
    (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) : m.DolOrbit r :=
  Quotient.mk (m.graphRel r) (m.dolCoordinates r hr b u)

variable [RegularSpace X] [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

/-- The analytic orbit space is equivalent to the actual degree-zero
relative Higgs stalk. Every orbit lifts locally to a genuine Higgs section. -/
theorem graphDolbeault :
    ∃ e : HiggsGerm hf family r ≃ m.DolOrbit r,
      (∀ b u, e (u,Exp hf family surj dim r b) = m.dolClass r hr b u) ∧
      ∀ z : m.DolOrbit r, ∃ (W : Opens S) (h : r ∈ W) (a : HiggsSections hf family surj dim W),
        e (higgsValue hf family surj dim a ⟨r,h⟩) = z := by
  let T := fiberQuotient hf family r × ↥(hodgeKernel E D hf (productsOfCurve family) r)
  let F : T → HiggsGerm hf family r := fun x => (x.2,Exp hf family surj dim r x.1)
  let G : T → m.DolOrbit r := fun x => m.dolClass r hr x.1 x.2
  have hF : Function.Surjective F := by
    rintro ⟨u,v⟩
    obtain ⟨b,rfl⟩ := (period_exact hf family surj dim r).2.2 v
    exact ⟨(b,u),rfl⟩
  have hG : Function.Surjective G := by
    intro t
    refine Quotient.inductionOn t ?_
    intro z
    have h₀ (v : Two k) : DifferentiableAt ℂ (fun w : Two k => w) v := differentiableAt_id
    obtain ⟨b,hb⟩ := m.abel_surj r hr (fun y => (z.val y).1)
      (z.property.mono fun y h =>
        (mdifferentiableAt_iff_differentiableAt.mpr (h₀ (z.val y)).fst).comp y h)
    obtain ⟨u,hu⟩ := m.field_surj r hr (fun y => (z.val y).2)
      (z.property.mono fun y h =>
        (mdifferentiableAt_iff_differentiableAt.mpr (h₀ (z.val y)).snd).comp y h)
    refine ⟨(b,u),Quotient.sound (s := m.graphRel r) ?_⟩
    refine ⟨hu,0,?_⟩
    filter_upwards [hb] with y hy
    change (z.val y).1 = m.abel r hr b y + proj (m.π y) (intCoords 0)
    have h : intCoords (0 : IntPair k) = 0 := by ext <;> simp [intCoords]
    simp [hy,h,proj]
  have he (x y : T) : F x = F y ↔ G x = G y := by
    apply (m.dol_eq_iff_pair r hr surj dim x.1 y.1 x.2 y.2).trans
    exact ⟨fun h => Quotient.sound (s := m.graphRel r) h,fun h => Quotient.exact h⟩
  obtain ⟨e,he'⟩ := matchSurjections hF hG he
  refine ⟨e,fun b u => he' (b,u),?_⟩
  intro z
  obtain ⟨u,rfl⟩ := e.surjective z
  obtain ⟨W,h,a,ha⟩ := higgsValue_full hf family surj dim r u
  exact ⟨W,h,a,congrArg e ha⟩

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
