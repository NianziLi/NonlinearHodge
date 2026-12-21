import NonlinearBKNMorphism.Geometry.Correspondence.WedgeDegree
import NonlinearBKNMorphism.Geometry.Correspondence.BundleIdentities

/-!
# The degree identity with the volume determined by the source metric

The inverse Gram density produces a finite atlas on the compact source.
The degree of each graph is then written with the exterior integrals of
Definition 5.22 and the two correction forms on the base.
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

open Sections SmoothMorphism Bochner
open NzLean.DifferentialGeometry.Definition216

section Volume

variable (H : RealConnection B V P.f)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    [FiniteDimensional ℝ B] [MeasurableSpace (B × V)] [BorelSpace (B × V)]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

local notation "baseBasis" => Module.finBasis ℝ (B × V)

/-- The volume and its integration atlas are constructed from the
same covariant source tensor. -/
def sourceAtlas : VolumeAtlas (sourceVolume H h cont) (baseBasis).addHaar :=
  (VolumeCover.fromJacobians _ _
    ((sourceMetric H h cont).inverseDensity baseBasis (sourceDim B V))).inBasis baseBasis

theorem sourceAtlas_regular (i : Fin (sourceAtlas H h cont).count) :
    ContinuousOn ((sourceAtlas H h cont).patch i).jac
      ((sourceAtlas H h cont).patch i).chart.source := by
  let J := (sourceMetric H h cont).inverseDensity baseBasis (sourceDim B V)
  let C := VolumeCover.fromJacobians _ _ J
  exact (J (C.index i)).regular.congr (fun x hx => Set.indicator_of_mem hx _)

end Volume

namespace Hamiltonian

open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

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
    [MeasurableSpace X] [MeasurableSpace (B × V)]
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)

local notation "mGraph" => bundleMetric H g₁ g₂ h

open Coupling.Global

variable [BorelSpace X] [CompactSpace X] [BorelSpace (B × V)]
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

include smooth₁ smooth₂ closed₁ closed₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- Theorem 6.10(i) with the top exterior power of the source metric and
the unnormalized exterior power in each of the degree integrals. -/
theorem morphism_wedge_degree [ConnectedSpace Y] [ConnectedSpace U]
    (moment₁ : SmoothAlong (V := V) P.f (realPotential c))
    (moment₂ : SmoothAlong (V := W) Q.f (realPotential d))
    (C₁ : CurvatureHamiltonian H Ω₁ (realPotential c))
    (C₂ : CurvatureHamiltonian G Ω₂ (realPotential d))
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      let C := F.unitaryChart mGraph hf
      let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
        I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ (basic z.1) (basic z.2)
      ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂sourceVolume H h cont) -
        (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂sourceVolume H h cont) =
        sourceDim B V * δ) ∧
      (F.IsFlat D₁ D₂ → δ = 0) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0)) := by
  have hc := morphism_degree_of_closed h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ closed₁ closed₂ (sourceAtlas H h cont) (sourceAtlas_regular H h cont)
    cont moment₁ moment₂ C₁ C₂ hn
  have he (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic) :=
    F.metricDegree_eq_wedgeDegree hf H G g₁ g₂ h cont θ η θbar ηbar hs ht ind₁ ind₂
      (continuousForm_of_smooth smooth₁) (continuousForm_of_smooth smooth₂) hn
  simp only [he] at hc
  exact hc

end Hamiltonian

end
end NonlinearBKNMorphism.Graphs
