import NonlinearBKNMorphism.Geometry.Correspondence.BundleClosed
import NonlinearBKNMorphism.Geometry.Correspondence.SourceBalance
import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureAction

/-!
# The correspondence from fiberwise comoments

The same maps on vertical fields give the local Hamiltonian tests and
the curvature potentials. The descended forms are closed by the
horizontal Bianchi identity. The balance used in the graph calculation
comes from the source through fiber integration.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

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

variable {R T : Type u}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)]
    [∀ z, Module ℝ (M z)] [∀ z, IsScalarTower ℝ ℂ (M z)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    {E' ι' : Z → Type*} [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : (x : X) → Presentation g₁ H θ θbar x R (L x) (E x) (ι x))
    (d : (z : Z) → Presentation g₂ G η ηbar z T (M z) (E' z) (ι' z))
    (hs : SmoothConjugateField P θbar) (ht : SmoothConjugateField Q ηbar)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    [FiniteDimensional ℝ B]
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (flat₁ : ∀ x, (c x).Flat) (higgs₁ : ∀ x, (c x).Higgs)
    (flat₂ : ∀ z, (d z).Flat) (higgs₂ : ∀ z, (d z).Higgs)
    [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)


local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X]
    [Measure.IsAddHaarMeasure ν]
    (degreeAtlas : VolumeAtlas μ ν)
    (jac : ∀ i, ContinuousOn (degreeAtlas.patch i).jac (degreeAtlas.patch i).chart.source)
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

variable [Measure.IsAddHaarMeasure τ]
    [MeasurableSpace Y] {δ : Measure Y} {dV : Measure V}
    [Measure.IsAddHaarMeasure dV] {C : VolumeAtlas δ dV}
    (a : Balanced degreeAtlas (sourceDim B V))
    (D : FiberBlocks (T := degreeAtlas) a A₀ C P.f) (O : D.Transitions)
    (projects : ∀ i j x, x ∈ (degreeAtlas.patch (D.patch i j)).chart.source →
      ((degreeAtlas.patch (D.patch i j)).chart x).1 = (A₀.patch i).chart (P.f x))
    (den : ∀ i, ContinuousOn (A₀.patch i).jac (A₀.patch i).chart.source)
    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)
    (ci : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart.symm (A₀.patch i).chart.target)

variable (hv : ∀ i x, x ∈ (degreeAtlas.patch i).chart.source → ∀ j, a.v i x j =
      degreeAtlas.coordVector (fun z =>
        (sourceModel (bundleMetric H g₁ g₂ h) z).frame j) i x)
    (hw : ∀ i x, x ∈ (degreeAtlas.patch i).chart.source → ∀ j, a.w i x j =
      degreeAtlas.coordVector (fun z => (inducedJ P H).J z
        ((sourceModel (bundleMetric H g₁ g₂ h) z).frame j)) i x)


variable
    {m₁ : FiberComoment B V P.f} {m₂ : FiberComoment B W Q.f}
    (law₁ : m₁.HamiltonianLaw Ω₁) (law₂ : m₂.HamiltonianLaw Ω₂)
    (pr₁ : m₁.Parallel H) (pr₂ : m₂.Parallel G)

include O projects den cf ci hv hw smooth₁ smooth₂ closed₁ closed₂ cont jac
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
/-- One pair of closed corrections for the two bundles. The full
energy identity and both directions of the degree criterion hold
simultaneously for all smooth fiberwise holomorphic morphisms. -/
theorem fiberwise_hodge [ConnectedSpace Y] [ConnectedSpace U]
    (ρ : CurvatureAction c m₁) (ρ' : CurvatureAction d m₂)
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      (Subfibrations.ClosedTwo z.1 ∧ Subfibrations.ClosedTwo z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      ((∫ x, Frame.prime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
          (basic z.1) (basic z.2) μ) ∧
      (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
          ω₁ ω₂ (basic z.1) (basic z.2) μ = 0)) := by
  let _ := realBaseSmooth B S
  obtain ⟨z,⟨a₁,a₂,prop⟩,uniq⟩ :=
    source_morphism_hodge h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
      smooth₁ smooth₂ closed₁ closed₂ (ρ.toFiberAction.localParallel hs law₁ pr₁ ind₁)
      (ρ'.toFiberAction.localParallel ht law₂ pr₂ ind₂) degreeAtlas jac cont a D O projects
      den cf ci hv hw (FiberComoment.smooth_along ρ.represents law₁)
      (FiberComoment.smooth_along ρ'.represents law₂)
      (FiberComoment.curvature_hamiltonian ρ.represents law₁)
      (FiberComoment.curvature_hamiltonian ρ'.represents law₂) hn
  have o₁ := fun x b v hv => ind₁.orthogonal x b ⟨v,hv⟩
  have o₂ := fun x b v hv => ind₂.orthogonal x b ⟨v,hv⟩
  obtain ⟨w₁,⟨hw₁,hc₁,he₁⟩,_⟩ :=
    bundle_minimal_closed (P := P) ρ.represents law₁ pr₁ smooth₁ closed₁ o₁
  obtain ⟨w₂,⟨hw₂,hc₂,he₂⟩,_⟩ :=
    bundle_minimal_closed (P := Q) ρ'.represents law₂ pr₂ smooth₂ closed₂ o₂
  obtain ⟨y₁,_,u₁⟩ :=
    bundle_minimal_of_comoment (P := P) ρ.represents law₁ smooth₁ closed₁ o₁
  obtain ⟨y₂,_,u₂⟩ :=
    bundle_minimal_of_comoment (P := Q) ρ'.represents law₂ smooth₂ closed₂ o₂
  have e₁ := (u₁ z.1 a₁).trans (u₁ w₁ ⟨hw₁,he₁⟩).symm
  have e₂ := (u₂ z.2 a₂).trans (u₂ w₂ ⟨hw₂,he₂⟩).symm
  refine ⟨z,⟨a₁,a₂,⟨e₁.symm ▸ hc₁,e₂.symm ▸ hc₂⟩,prop⟩,?_⟩
  exact fun z' hz => uniq z' ⟨hz.1,hz.2.1,hz.2.2.2⟩


variable (pres₁ : PreservesFiberForm g₁ H) (pres₂ : PreservesFiberForm g₂ G)
    (f₁ : FiberAction c m₁) (f₂ : FiberAction d m₂)

local notation "CC" => (F.unitaryChart mGraph hf)

include O projects den cf ci hv hw smooth₁ smooth₂ cont jac pres₁ pres₂ f₁ f₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
/-- Theorem 6.10(ii) with a parallel fiberwise comoment. No curvature
potential or closed extension is required in this implication. -/
theorem fiberwise_anomaly [Nonempty Y]
    (idx : Fin degreeAtlas.count → Fin A₀.count)
    (maps : ∀ i x, x ∈ (degreeAtlas.patch i).chart.source →
      P.f x ∈ (A₀.patch (idx i)).chart.source)
    (smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (degreeAtlas.patch i).chart.symm
      (degreeAtlas.patch i).chart.target) :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  exact source_morphism_anomaly F hf h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ (f₁.localParallel hs law₁ pr₁ ind₁) (f₂.localParallel ht law₂ pr₂ ind₂)
    degreeAtlas jac cont a D O projects den cf ci hv hw pres₁ pres₂ idx maps smooth

/-- The zero-correction correspondence, using the vertical Hamiltonian
equation and parallelism of the original comoments. -/
def fiberwiseDegreeZeroEquiv [Nonempty Y]
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // F.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ mGraph ω₁ ω₂ μ} :=
  sourceDegreeZeroEquiv h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ (f₁.localParallel hs law₁ pr₁ ind₁) (f₂.localParallel ht law₂ pr₂ ind₂)
    degreeAtlas jac cont a D O projects den cf ci hv hw pres₁ pres₂ Z₁ Z₂ hn

end NonlinearBKNMorphism.Graphs.Hamiltonian
