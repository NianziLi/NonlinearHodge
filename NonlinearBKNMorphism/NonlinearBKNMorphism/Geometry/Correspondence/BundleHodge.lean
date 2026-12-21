import NonlinearBKNMorphism.Geometry.Correspondence.BundleHamiltonian
import NonlinearBKNMorphism.Geometry.Correspondence.SectionForms
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# A section criterion from the curvature Hamiltonian

The smooth connection determines the local lifts in the minimal
coupling argument. Smoothness of the comoment of the curvature is
expressed in charts of the base. The descended correction is unique
and independent of the choice of section.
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
    (fc : FrameCharts balanced fr) (b : ModelChanges atlas)
    (reg : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (par : ∀ x, ParallelAt c x)
    (ωX : Subfibrations.TwoForm (B × V) X)
    (ind : Induces g H (fun x => bilinear (Global.val ωX x)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)

open Coupling.Global

variable [CompactSpace S] [BorelSpace B] [OpensMeasurableSpace S] [Measure.IsAddHaarMeasure ν]
    [ConnectedSpace Y]

include fc b reg par ind hf hg in
/-- Corollary 4.19 with the Hamiltonian condition tested on vertical
tangent vectors to X and the bracket of the actual horizontal lifts. -/
theorem bundle_hodge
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
  exact section_hodge_of_closed c hs fc b reg par ωX ind hf hg (bundle_submersion P)
    smooth closed (smooth_block H smooth) (hm.total_smooth P.smooth)
    (bundle_hamiltonian_cover hm ham) A D hA hD hn

end NonlinearBKNMorphism.Graphs.Hamiltonian
