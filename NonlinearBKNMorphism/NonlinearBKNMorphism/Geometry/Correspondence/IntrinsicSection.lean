import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicComoment
import NonlinearBKNMorphism.Analysis.Bochner.HermitianSections

/-!
# A section criterion with local comoment data

A chart used to test parallelism at a point need not be an integration
chart. The derivatives of the two changes of frame contribute the same
term in the two directions, as verified by the local comoment tests.
For a Kähler base we use the balanced atlas of the original volume form.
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

universe u v w z


variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}


variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    [FiniteDimensional ℝ B] {n : ℕ} [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {atlas : VolumeAtlas μ ν}
    {balanced : Balanced atlas n} {fr : S → Module.Basis (Fin n) ℂ B}
    (fc : FrameCharts balanced fr)
    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (atlas.patch i).chart
      (atlas.patch i).chart.source)
    (par : ∀ x, LocalParallel c x)
    (ωX : Subfibrations.TwoForm (B × V) X)
    (ind : Induces g H (fun x => bilinear (Global.val ωX x)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)

/-- Express each of the Hamiltonians on the atlas used in the
integral. The pointwise equations are tested in arbitrary local charts. -/
def intrinsicPotentials (η : Subfibrations.TwoForm B S) (corr : Corrected c ωX η) :
    SectionPotentials fc (factors c hs ωX η corr (verticalModel g) ind hf hg) where
  h i := inChart c (atlas.patch i).chart
  smooth i := inChart_regular (cf i) (fc.smooth i) par
  tests i x s he hsrc j := by
    subst s
    exact (par x).tests hsrc (cf i) (fc.smooth i) hs (verticalModel g x)
      (fr (P.f x) j) (balanced.v i (P.f x) j) (balanced.w i (P.f x) j)
      (fc.first i _ hsrc j) (fc.second i _ hsrc j)

open Coupling.Global

variable [CompactSpace S] [BorelSpace B] [OpensMeasurableSpace S] [Measure.IsAddHaarMeasure ν]
    [ConnectedSpace Y]

include fc cf par ind hf hg in
/-- Corollary 4.19 on a balanced base with a closed extension and
the Hamiltonian condition on the curvature of the actual lifts. The
unique basic correction is independent of the section. -/
theorem intrinsic_bundle_hodge
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (hm : SmoothAlong (V := V) P.f (realPotential c))
    (ham : CurvatureHamiltonian H ωX (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hn : 0 < n) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ degree μ fr
          (sectionForm u (fun x => bilinear (Global.val ωX x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  let _ := realBaseSmooth B S
  obtain ⟨η,⟨hη,hc⟩,uniq⟩ :=
    correction c ωX ind (bundle_submersion P) smooth closed (smooth_block H smooth)
      (hm.total_smooth P.smooth) (bundle_hamiltonian_cover hm ham)
  refine ⟨η,⟨hη,hc,?_⟩,fun τ ht => uniq τ ⟨ht.1,ht.2.1⟩⟩
  intro u
  exact SectionPotentials.of_presentation u A D c ωX η ind smooth hη hc hf hg fc
    (intrinsicPotentials c hs fc cf par ωX ind hf hg η hc) hA hD hn

end NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Coupling
open scoped Manifold Topology ContDiff

universe u v w z

section Applications

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  (fr : S → Module.Basis (Fin n) ℂ B)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hunit : Unitary Ω fr) (hn : 0 < n)

open Graphs.Hamiltonian

local instance intrinsicRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance intrinsicRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) n
local notation "W" => (fun x => bilinear (Global.val ωX x))

open Global
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [ConnectedSpace Y]
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

include hunit hn in
/-- Corollary 4.19 for a Kähler base. The volume and the balanced atlas
come from the given Kähler form and the parallelism tests are local. -/
theorem intrinsic_kahler_section
    (hd : Subfibrations.ClosedTwo Ω)
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (par : ∀ x, LocalParallel c x)
    (ind : Induces g H W) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (hm : SmoothAlong (V := V) P.f (realPotential c))
    (ham : CurvatureHamiltonian H ωX (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ degree vol fr
          (sectionForm u W - (fun s a b => Global.val η s ![a,b])) = 0 := by
  have hk := baseMetric_kahler Ω hΩ (Module.finBasis ℝ B) hd
  have fc := (baseMetric Ω hΩ).frameCharts (Module.finBasis ℝ B) (fr := fr) hunit hk
  exact intrinsic_bundle_hodge c hs fc (fun _ => contMDiffOn_chart) par ωX ind hf hg
    smooth closed hm ham A D hA hD hn

end Applications

end NonlinearBKNMorphism.Bochner
