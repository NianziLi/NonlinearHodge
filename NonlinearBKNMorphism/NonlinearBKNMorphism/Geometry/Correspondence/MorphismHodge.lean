import NonlinearBKNMorphism.Geometry.Correspondence.GraphMeasure
import NonlinearBKNMorphism.Geometry.Correspondence.BundleHamiltonian

/-!
# The morphism correspondence with a balanced base

The metric and integration charts of the degree are fixed throughout.
For each graph a second measure is constructed by gluing the vertical
volume densities. Its use is confined to the implication from flatness.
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
    (D : ModelChanges A₀)
    (reg₁ : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (reg₂ : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs d))
    (par₁ : ∀ x, ParallelAt c x) (par₂ : ∀ z, ParallelAt d z)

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

include smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ cont jac
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ fc reg in
/-- A single pair of corrections works for all morphisms, all of which
are measured against the original volume of the source. -/
theorem morphism_hodge [ConnectedSpace Y] [ConnectedSpace U]
    (moment₁ : SmoothAlong (V := V) P.f (realPotential c))
    (moment₂ : SmoothAlong (V := W) Q.f (realPotential d))
    (C₁ : CurvatureHamiltonian H Ω₁ (realPotential c))
    (C₂ : CurvatureHamiltonian G Ω₂ (realPotential d))
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
          ω₁ ω₂ (basic z.1) (basic z.2) μ = 0)) := by
  let _ := realBaseSmooth B S
  exact morphism_hodge_of_closed h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
    smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ degreeAtlas jac cont
    (smooth_block H smooth₁) (smooth_block G smooth₂)
    (moment₁.total_smooth P.smooth) (moment₂.total_smooth Q.smooth)
    (bundle_hamiltonian_cover moment₁ C₁) (bundle_hamiltonian_cover moment₂ C₂) hn
    (fun F hf _ => graph_cover F hf ind₁ ind₂ b smooth₁ smooth₂ closed₁ closed₂ fc reg ν)

/-- At zero correction this is an equivalence over the set of smooth
maps. In particular the arrow in each direction fixes the underlying map. -/
def morphismDegreeZeroEquiv
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // F.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ mGraph ω₁ ω₂ μ} := by
    let _ := realBaseSmooth B S
    exact hamiltonianDegreeZeroEquiv h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
      smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ degreeAtlas jac cont Z₁ Z₂ hn
      (fun F hf _ => graph_cover F hf ind₁ ind₂ b smooth₁ smooth₂ closed₁ closed₂ fc reg ν)

end NonlinearBKNMorphism.Graphs.Hamiltonian
