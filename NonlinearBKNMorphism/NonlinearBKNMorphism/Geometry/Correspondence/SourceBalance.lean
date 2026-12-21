import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectedFrames
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicHodge

/-!
# The correspondence with balance on the source

In product charts the closed columns of the inverse form can be
integrated along the fibers. The resulting auxiliary base volume and
frame are used only in the proof. The degree keeps the original
metric and measure on the source.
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
    (par₁ : ∀ x, LocalParallel c x) (par₂ : ∀ z, LocalParallel d z)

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

omit [BorelSpace X] [CompactSpace X] [Measure.IsAddHaarMeasure ν] in
include O projects den cf ci hv hw in
/-- A single base frame and a single closed density serve all graphs. -/
theorem push_source [Nonempty Y] :
    ∃ (b : S → Module.Basis (Fin (Module.finrank ℝ B / 2)) ℂ B)
      (g : Balanced A₀ (Module.finrank ℝ B / 2)), FrameCharts g b := by
  have h₀ : D.Framed (fun x => (sourceModel mGraph x).frame)
      (fun x j => (I₁).J x ((sourceModel mGraph x).frame j)) := {
    projects := projects
    first := hv
    second := hw
    spans := fun x => (sourceModel mGraph x).spans
    complex := fun x j => (I₁).base x _ }
  exact h₀.pushforward (P.smooth.mdifferentiable (by decide)) O den cf ci

include O projects den cf ci hv hw smooth₁ smooth₂ closed₁ closed₂ par₁ par₂ cont jac
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- The degree identity and the two implications with a balanced
source atlas and its fiber blocks. No base balance is assumed. -/
theorem source_morphism_hodge [ConnectedSpace Y] [ConnectedSpace U]
    (moment₁ : SmoothAlong (V := V) P.f (realPotential c))
    (moment₂ : SmoothAlong (V := W) Q.f (realPotential d))
    (C₁ : CurvatureHamiltonian H Ω₁ (realPotential c))
    (C₂ : CurvatureHamiltonian G Ω₂ (realPotential d))
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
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
  obtain ⟨b,g,fc⟩ := push_source (g₁ := g₁) (g₂ := g₂) h degreeAtlas a D O projects den cf ci hv hw
  exact intrinsic_morphism_hodge h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
    smooth₁ smooth₂ closed₁ closed₂ par₁ par₂ degreeAtlas jac cont fc cf
    moment₁ moment₂ C₁ C₂ hn


variable (pres₁ : PreservesFiberForm g₁ H) (pres₂ : PreservesFiberForm g₂ G)

include O projects den cf ci hv hw smooth₁ smooth₂ par₁ par₂ pres₁ pres₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- The flat implication of Theorem 6.10(ii). Mixed closedness is
obtained from preservation of the two vertical symplectic forms. -/
theorem source_flat_to_higgs [Nonempty Y] (hF : F.IsFlat D₁ D₂)
    (hf : F.FiberwiseHolomorphic) : F.IsHiggs I₁ I₂ T₁ T₂ := by
  obtain ⟨b,g,fc⟩ := push_source (g₁ := g₁) (g₂ := g₂) h degreeAtlas a D O projects den cf ci hv hw
  let _ := realBaseSmooth B S
  exact intrinsic_flat_to_higgs c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
    smooth₁ smooth₂ par₁ par₂ fc cf F hf h ν
    (pres₁.mixed_closed (C := B × V) ind₁ smooth₁)
    (pres₂.mixed_closed (C := B × V) ind₂ smooth₂) hF

local notation "CC" => (F.unitaryChart mGraph hf)

include O projects den cf ci hv hw smooth₁ smooth₂ par₁ par₂ pres₁ pres₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ jac cont in
/-- Both integral statements about the anomaly and the flat implication,
using symplectic transport on the two bundles. -/
theorem source_morphism_anomaly [Nonempty Y]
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
  obtain ⟨e,hg,_⟩ := intrinsic_anomaly F hf h c d hs ht higgs₁ higgs₂ cf ci par₁ par₂
    idx maps smooth cont jac a hv hw
  refine ⟨e,hg,fun hF => ?_⟩
  have h₀ := source_flat_to_higgs F h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ par₁ par₂ degreeAtlas a D O projects den cf ci hv hw pres₁ pres₂ hF hf
  exact ⟨h₀,hg h₀⟩

/-- Theorem 1.13 at zero correction. The two maps in this equivalence
preserve the underlying smooth morphism by definition. -/
def sourceDegreeZeroEquiv [Nonempty Y]
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // F.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ mGraph ω₁ ω₂ μ} where
  toFun f := ⟨f.val, by
    have hF := f.property.1
    have hg := source_flat_to_higgs f.val h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
      smooth₁ smooth₂ par₁ par₂ degreeAtlas a D O projects den cf ci hv hw pres₁ pres₂
      f.property.2 hF
    exact ⟨hg,(degree_identity_of_corrected f.val hF h c d hs ht Z₁ Z₂ ind₁ ind₂ flat₁
      higgs₁ flat₂ higgs₂ smooth₁ smooth₂ degreeAtlas jac cont hn).2.1 f.property.2⟩⟩
  invFun f := ⟨f.val, by
    obtain ⟨hg,hz⟩ := f.property
    have hF := f.val.fiberwise_of_pseudoholomorphic I₁ I₂ hg.1
    exact ⟨hF,((degree_identity_of_corrected f.val hF h c d hs ht Z₁ Z₂ ind₁ ind₂ flat₁
      higgs₁ flat₂ higgs₂ smooth₁ smooth₂ degreeAtlas jac cont hn).2.2 hg).2.mpr hz⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end NonlinearBKNMorphism.Graphs.Hamiltonian
