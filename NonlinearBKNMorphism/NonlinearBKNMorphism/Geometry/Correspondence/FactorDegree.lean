import NonlinearBKNMorphism.Geometry.Correspondence.HorizontalForms
import NonlinearBKNMorphism.Geometry.Products.Directions

/-!
# The graph degree from data on the two factors

The two fields, both curvatures, the real form preserved by the
connection and the minimal coupling equation are specified on each
bundle for arbitrary base directions. Pulling them back to the graph
and taking the direct sum gives all the directional hypotheses of the
degree argument.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

namespace SmoothMorphism

/-- Data at an individual bundle, in the vertical metric coordinates.
The base direction need not have unit length or even be nonzero. -/
structure FactorData (I : TotalJ P) (θ : HiggsTensor P) (H : Horizontal P)
    (m : (x : X) → Hermitian _ (P.J x))
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x))
    (Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (L : X → Type*) [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] where
  alt : ∀ x, (Ω x).IsAlt
  res : ∀ x (v w : verticalSpace B V P.f x), Ω x v.val w.val = ((m x).form v w).im
  orth : ∀ x r (v : verticalSpace B V P.f x), Ω x ((H.unshift I θ).lift x r) v.val = 0
  dir : (x : X) → B → Direction (EuclideanSpace ℂ (Fin (firstDim P x))) (L x)
  theta : ∀ x r, (e x).toEuclidean (θ.theta x r) = (dir x r).ev (dir x r).theta
  bar : ∀ x r, (e x).toEuclidean (H.anti I x r) = (dir x r).ev (dir x r).thetaBar
  preserves : ∀ x r, (dir x r).Preserves
  curvature : ∀ x r, (dir x r).curvature = 0
  pseudo : ∀ x r, (dir x r).pseudoDouble = 0
  coupling : ∀ x r, Ω x ((H.unshift I θ).lift x r) ((H.unshift I θ).lift x (Complex.I • r)) =
    -(dir x r).μ (diag ⁅(dir x r).A, (dir x r).B⁆) + ζ (P.f x) r (Complex.I • r)

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric) ω₁ ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric) ω₂ ζ₂ M)

include d e in
theorem restrictions_of_factors : F.ProductRestrictions K θ η H G metric hf ω₁ ω₂ where
  first_alt := d.alt
  second_alt := e.alt
  first_res := d.res
  second_res := e.res
  first_orth x i v := by
    rw [GraphChart.first_horizontal]
    let y := ((F.unitaryChart metric hf).identify x).symm v
    change ω₁ x _ y.1.val + ω₂ (F.map x) _ y.2.val = 0
    rw [d.orth, e.orth, add_zero]
  second_orth x i v := by
    rw [GraphChart.second_horizontal]
    let y := ((F.unitaryChart metric hf).identify x).symm v
    change ω₁ x _ y.1.val + ω₂ (F.map x) _ y.2.val = 0
    rw [d.orth, e.orth, add_zero]

/-- The direction used by the graph is the split field evaluated on
the projection of the frame vector to the base. -/
def graphDirection (x : X) (i : Fin (sourceDim B V)) :
    Direction (F.HilbertPair x) (L x × M (F.map x)) :=
  let r := bundleD (B := B) (V := V) P.f x ((F.unitaryChart metric hf).frame x i)
  Products.product (d.dir x r) (e.dir (F.map x) r)

theorem graph_compatible :
    Frame.Compatible ((F.unitaryChart metric hf).coeff K θ η H G) (F.graphDirection hf d e) where
  theta x i := by
    let r := bundleD (B := B) (V := V) P.f x ((F.unitaryChart metric hf).frame x i)
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext (d.theta x r) (e.theta (F.map x) r)
  thetaBar x i := by
    change (F.unitaryChart metric hf).bMap K H G x ((F.unitaryChart metric hf).frame x i) = _
    rw [GraphChart.bar_pair]
    let r := bundleD (B := B) (V := V) P.f x ((F.unitaryChart metric hf).frame x i)
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext (d.bar x r) (e.bar (F.map x) r)
  preserves x i := Products.product_preserves _ _ (d.preserves _ _) (e.preserves _ _)
  pseudo x i := Prod.ext (d.pseudo _ _) (e.pseudo _ _)

theorem graph_curvature (x : X) (i : Fin (sourceDim B V)) :
    (F.graphDirection hf d e x i).curvature = 0 :=
  Prod.ext (d.curvature _ _) (e.curvature _ _)

theorem graph_minimal (h : (F.unitaryChart metric hf).ProductForms K θ η H G ω₁ ω₂ metric) :
    Frame.Minimal (F.graphDirection hf d e) ((F.unitaryChart metric hf).productPair K θ η H G ω₁ ω₂ h)
      ((F.unitaryChart metric hf).basicSum ζ₁ ζ₂) := by
  intro x i
  let r := bundleD (B := B) (V := V) P.f x ((F.unitaryChart metric hf).frame x i)
  have hc := e.coupling (F.map x) r
  rw [show Q.f (F.map x) = P.f x from congrFun F.over x] at hc
  simp only [GraphChart.productPair, GraphChart.first_horizontal, GraphChart.second_horizontal,
    GraphChart.basicSum, I.base, LinearMap.add_apply]
  exact Products.product_zeta (d.dir x r) (e.dir (F.map x) r) _ _ _ _ (d.coupling x r) hc

/-- The four scalar traces occurring in the degree. -/
structure RegularTraces (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q) (metric : GraphMetric P Q I)
    (ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) : Prop where
  first : Continuous ((F.unitaryChart metric hf).firstTrace ω₁)
  second : Continuous ((F.unitaryChart metric hf).secondTrace ω₂)
  basic : Continuous ((F.unitaryChart metric hf).basicTrace ζ₁ ζ₂)
  tangent : Continuous ((F.unitaryChart metric hf).tangentialTrace K θ η H G)

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- On Higgs maps the second energy vanishes and the first energy equals
the sum of the four signed traces. Neither energy needs a separate
regularity assumption. -/
def degree_of_factors (h : F.IsHiggs I K θ η)
    (R : F.RegularTraces hf K θ η H G metric ω₁ ω₂ ζ₁ ζ₂) :
    F.DegreeHypotheses K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ (fun x => L x × M (F.map x)) := by
  let C := F.unitaryChart metric hf
  let u := F.restrictions_of_factors hf d e
  let p := ProductRestrictions.forms K θ η H G metric F hf ω₁ ω₂ u
  have hz : Frame.doublePrime (C.operators K θ η H G) = 0 :=
    funext ((Frame.double_zero_iff _).mpr ((F.unitary_higgs_iff metric hf K θ η H G).mp h))
  have hi : ∀ {f : X → ℝ}, Continuous f → Integrable f μ :=
    fun {_} a => a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨u, hi R.first, hi R.second, hi R.basic, hi R.tangent, F.graphDirection hf d e,
    F.graph_compatible hf d e, F.graph_minimal hf d e p, F.graph_curvature hf d e,
    ?_, by rw [hz]; exact continuous_const⟩
  refine (((R.first.add R.second).sub R.basic).add R.tangent).congr fun x => ?_
  have a : Frame.prime (C.operators K θ η H G) x - Frame.doublePrime (C.operators K θ η H G) x =
      Frame.density (C.coeff K θ η H G) C.tangent (C.productPair K θ η H G ω₁ ω₂ p)
        (C.basicSum ζ₁ ζ₂) x :=
    Frame.harmonic_difference _ _ _ _ _ (F.graph_compatible hf d e) (F.graph_minimal hf d e p)
      (F.graph_curvature hf d e) x
  rw [hz, Pi.zero_apply, sub_zero, GraphChart.product_density] at a
  exact a.symm

variable [μ.IsOpenPosMeasure]
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {σ : Measure S} {da : Measure B} [Measure.IsAddHaarMeasure da]
    {atlas : Bochner.VolumeAtlas σ da} {g : Bochner.Balanced atlas a}
    {ν : (s : S) → Measure {x // P.f x = s}}
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    {N : Type*} [LieRing N] [LieAlgebra ℂ N] [Module ℝ N]

include d e in
/-- Theorem 1.12 with the two sets of Hamiltonian data independent of
the map. Traces are needed only on Higgs maps, variations only on flat maps. -/
theorem factor_correspondence (hn : 0 < sourceDim B V)
    (R : F.IsHiggs I K θ η → F.RegularTraces hf K θ η H G metric ω₁ ω₂ ζ₁ ζ₂)
    (T : F.IsFlat H G → ∃ (β : Bochner.Primitive g)
      (t : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (F.baseOperators K θ η H G metric hf b) β), t.Harmonic) :
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0 ∧
      F.IsHiggs I K θ η) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) := by
  have deg (h : F.IsHiggs I K θ η) := F.metric_degree_criterion K θ η H G metric hf
    ω₁ ω₂ ζ₁ ζ₂ μ hn (F.degree_of_factors hf d e μ h (R h))
  refine ⟨fun h => ?_, fun h => (deg h).2 h⟩
  obtain ⟨β,t,ht⟩ := T h
  have hg := F.flat_to_higgs_in_base K θ η H G metric hf b t ht h
  exact ⟨(deg hg).1 h, hg⟩

/-- Theorem 1.13. A single pair of factor data suffices for the whole
bijection. In particular the coefficient Lie algebra at the target may
vary with the image point. -/
def factorDegreeZeroEquiv
    (p : FactorData I θ H metric.first (firstModel metric) ω₁ 0 L)
    (q : FactorData K η G metric.second (secondModel metric) ω₂ 0 M)
    (hn : 0 < sourceDim B V)
    (R : ∀ f : SmoothMorphism P Q, ∀ h : f.IsHiggs I K θ η,
      f.RegularTraces (f.fiberwise_of_pseudoholomorphic I K h.1) K θ η H G metric ω₁ ω₂ 0 0)
    (T : ∀ f : SmoothMorphism P Q, ∀ h : f.FiberwiseHolomorphic, f.IsFlat H G →
      ∃ (β : Bochner.Primitive g) (t : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (f.baseOperators K θ η H G metric h b) β), t.Harmonic) :
    {f : SmoothMorphism P Q // f.FiberwiseHolomorphic ∧ f.IsFlat H G} ≃
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero K θ η H G metric ω₁ ω₂ μ} where
  toFun f := ⟨f.val, by
    obtain ⟨h0,h⟩ := (f.val.factor_correspondence f.property.1 p q μ b hn (R f.val)
      (T f.val f.property.1)).1 f.property.2
    exact ⟨h,h0⟩⟩
  invFun f := ⟨f.val, by
    obtain ⟨h,h0⟩ := f.property
    have hf := f.val.fiberwise_of_pseudoholomorphic I K h.1
    exact ⟨hf, ((f.val.factor_correspondence hf p q μ b hn (R f.val) (T f.val hf)).2 h).2.mpr h0⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
