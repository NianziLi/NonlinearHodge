import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicGraph
import NonlinearBKNMorphism.Geometry.Correspondence.AuxiliaryFactors
import NonlinearBKNMorphism.Geometry.Correspondence.MixedBalance
import NonlinearBKNMorphism.Geometry.Correspondence.BundleIdentities

/-!
# The graph correspondence from intrinsic moment functions

The flat implication uses only the components of the exterior derivative
with two vertical arguments. The closed extensions enter separately
in the identity for the corrected degree.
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
    [MeasurableSpace X] [MeasurableSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a k : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)
    (par₁ : ∀ x, LocalParallel c x) (par₂ : ∀ z, LocalParallel d z)

local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X]
    [BorelSpace (B × V)] [Measure.IsAddHaarMeasure ν]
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


variable [BorelSpace B] [Measure.IsAddHaarMeasure τ]
    (fc : FrameCharts g b)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)


include smooth₁ smooth₂ par₁ par₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ fc reg in
/-- Remark 6.11 with a balanced base. The comoment equations can be
tested in local frames of the original bundles. -/
theorem intrinsic_flat_to_higgs (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x)) (ν : Measure (B × V)) [Measure.IsAddHaarMeasure ν]
    (m₁ : MixedClosed (B × V) B P.f Ω₁) (m₂ : MixedClosed (B × V) B Q.f Ω₂)
    (hF : F.IsFlat D₁ D₂) : F.IsHiggs I₁ I₂ T₁ T₂ := by
  let _ := realBaseSmooth B S
  obtain ⟨ρ,A,k,⟨J⟩⟩ :=
    graph_cover_smooth F hf ind₁ ind₂ b smooth₁ smooth₂ fc reg ν
  let a' := graphBalance_mixed F hf h θ η θbar ηbar hs ht ind₁ ind₂ b J smooth₁ smooth₂ m₁ m₂
  let q := intrinsicGraphPotentials F hf h c d hs ht
    (auxiliary_corrected c) (auxiliary_corrected d)
    (auxiliary_induces c) (auxiliary_induces d) flat₁ higgs₁ flat₂ higgs₂ b
    reg fc.smooth par₁ par₂ J.idx J.maps J.smooth a' fc
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact q.flat_to_higgs hF

include smooth₁ smooth₂ closed₁ closed₂ par₁ par₂ cont jac
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ fc reg in
/-- A single pair of corrections and the integrated conclusions of
Theorems 1.12 and 6.10(i), for all fiberwise holomorphic morphisms. -/
theorem intrinsic_morphism_hodge [ConnectedSpace Y] [ConnectedSpace U]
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
  obtain ⟨z,⟨a₁,a₂,prop⟩,uniq⟩ :=
    morphism_degree_of_closed h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
      smooth₁ smooth₂ closed₁ closed₂ degreeAtlas jac cont moment₁ moment₂ C₁ C₂ hn
  refine ⟨z,⟨a₁,a₂,?_⟩,?_⟩
  · intro F hf
    obtain ⟨e,flat,higgs⟩ := prop F hf
    refine ⟨e,fun hF => ⟨flat hF,?_⟩,higgs⟩
    refine intrinsic_flat_to_higgs c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
      smooth₁ smooth₂ par₁ par₂ fc reg F hf h ν ?_ ?_ hF
    · intro p U ho hp t ht u v w _ _
      rw [(smooth_closed_plot smooth₁ closed₁ ho hp).2 t ht]
      rfl
    · intro p U ho hp t ht u v w _ _
      rw [(smooth_closed_plot smooth₂ closed₂ ho hp).2 t ht]
      rfl
  · rintro z' ⟨a₁',a₂',h'⟩
    refine uniq z' ⟨a₁',a₂',?_⟩
    intro F hf
    obtain ⟨e,flat,higgs⟩ := h' F hf
    exact ⟨e,fun hF => (flat hF).1,higgs⟩

end NonlinearBKNMorphism.Graphs.Hamiltonian
