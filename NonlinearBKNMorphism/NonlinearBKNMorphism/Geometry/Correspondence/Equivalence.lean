import NonlinearBKNMorphism.Geometry.Correspondence.GraphPullback

/-!
# The two frames in the morphism correspondence

A unitary graph frame computes the degree. The adapted frame in the
variation argument may have a different index set. Both refer to the
same smooth map, horizontal distributions and Higgs tensors.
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

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q}
    {E L : X → Type*} {n a k : ℕ}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    {σ : Measure S} [σ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts σ]
    {ν : (s : S) → Measure {x // P.f x = s}}
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    {da : Measure B} [Measure.IsAddHaarMeasure da]
    {atlas : Bochner.VolumeAtlas σ da} {balanced : Bochner.Balanced atlas a}

/-- The analytic hypotheses on one graph, prior to either integration.
The frame used to integrate over fibers is independent of the frame
measuring the degree. -/
structure GraphData (F : SmoothMorphism P Q) (I : TotalJ P) (K : TotalJ Q)
    (θ : HiggsTensor P) (η : HiggsTensor Q) (H : Horizontal P) (G : Horizontal Q)
    (metric : GraphMetric P Q I) (μ : Measure X) (n : ℕ)
    (ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (ν : (s : S) → Measure {x // P.f x = s})
    (balanced : Bochner.Balanced atlas a) (k : ℕ)
    (E L : X → Type*) (M : Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  C : GraphChart F I E n
  A : GraphChart F I E a
  proj : ∀ x, (C.tangent x).HasOrthogonalProjection
  adaptedProj : ∀ x, (A.tangent x).HasOrthogonalProjection
  forms : C.ProductForms K θ η H G ω₁ ω₂ metric
  first : Integrable (C.firstTrace ω₁) μ
  second : Integrable (C.secondTrace ω₂) μ
  basic : Integrable (C.basicTrace ζ₁ ζ₂) μ
  tangent : letI := proj
            Integrable (C.tangentialTrace K θ η H G) μ
  d : (x : X) → Fin n → Direction (E x) (L x)
  compatible : Frame.Compatible (C.coeff K θ η H G) d
  minimal : Frame.Minimal d (C.productPair K θ η H G ω₁ ω₂ forms) (C.basicSum ζ₁ ζ₂)
  curvature : ∀ x i, (d x i).curvature = 0
  hp : letI := proj
       Continuous (Frame.prime (C.operators K θ η H G))
  hq : letI := proj
       Continuous (Frame.doublePrime (C.operators K θ η H G))
  e : (x : X) → E x ≃ₗᵢ[ℂ] M
  variation : letI := adaptedProj
              ∀ s i, VariationPair k (ν s) (inFrame (A.operators K θ η H G) e P.f s i)
  hc : letI := adaptedProj
       Continuous (fiberConjugate (A.operators K θ η H G) e P.f ν)
  hy : letI := adaptedProj
       ∀ s i, Continuous (fun x => (inFrame (A.operators K θ η H G) e P.f s i x).conjugateEnergy)
  β : Bochner.Primitive balanced
  realizes : letI := adaptedProj
             RealizesBeta variation β

namespace GraphData

variable {metric : GraphMetric P Q I} {F : SmoothMorphism P Q}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    (D : GraphData F I K θ η H G metric μ n ω₁ ω₂ ζ₁ ζ₂ ν balanced k E L M)

def degree : ℝ :=
  letI := D.proj
  D.C.pullbackDegree K θ η H G ω₁ ω₂ ζ₁ ζ₂ μ

/-- Both conclusions of Theorem 1.12 with the unitary and variation data. -/
theorem morphism_correspondence (hf : F.FiberwiseHolomorphic) (hn : 0 < n) :
    (F.IsFlat H G → D.degree = 0 ∧ F.IsHiggs I K θ η) ∧
    (F.IsHiggs I K θ η → 0 ≤ D.degree ∧ (F.IsFlat H G ↔ D.degree = 0)) := by
  let _ := D.proj
  let _ := D.adaptedProj
  have h := (D.C.morphism_degree_pullback K θ η H G ω₁ ω₂ D.forms ζ₁ ζ₂ μ
    (ha := D.first) (hd := D.second) (hz := D.basic) (ht := D.tangent) (d := D.d)
    hf hn D.compatible D.minimal D.curvature D.hp D.hq).2
  exact ⟨fun hF => ⟨h.1 hF, D.A.flat_to_higgs K θ η H G σ ν D.e D.variation
    hf D.hc D.hy da D.β D.realizes hF⟩, h.2⟩

theorem flat_iff_higgs_degree_zero (hf : F.FiberwiseHolomorphic) (hn : 0 < n) :
    F.IsFlat H G ↔ F.IsHiggs I K θ η ∧ D.degree = 0 := by
  obtain ⟨p,q⟩ := D.morphism_correspondence hf hn
  exact ⟨fun h => (p h).symm, fun h => (q h.1).2.mpr h.2⟩

/-- Theorem 1.13, the map-preserving bijection for a common choice of
geometry with zero basic correction. The presentations required for
admissibility are treated separately in Admissible.lean. -/
def degreeZeroEquiv (hn : 0 < n)
    (data : ∀ f : {f : SmoothMorphism P Q // f.FiberwiseHolomorphic},
      GraphData f.val I K θ η H G metric μ n ω₁ ω₂ 0 0 ν balanced k E L M) :
    {f : {f : SmoothMorphism P Q // f.FiberwiseHolomorphic} // f.val.IsFlat H G} ≃
    {f : {f : SmoothMorphism P Q // f.FiberwiseHolomorphic} //
      f.val.IsHiggs I K θ η ∧ (data f).degree = 0} where
  toFun f := ⟨f.val, ((data f.val).flat_iff_higgs_degree_zero f.val.property hn).mp f.property⟩
  invFun f := ⟨f.val, ((data f.val).flat_iff_higgs_degree_zero f.val.property hn).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end GraphData

end

end NonlinearBKNMorphism.Graphs
