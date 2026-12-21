import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicPullback
import NonlinearBKNMorphism.Geometry.Correspondence.PseudoFlatIntegrable
import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas

/-!
# The harmonic pullback theorem from nonlinear harmonic data

The pseudocurvature gives the complex atlas on the total space.
The two curvatures imply holomorphicity and integrability of the
Higgs field. All simultaneous sections use the same atlas.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Graphs.Hamiltonian.GeometricData Graphs.SmoothMorphism
open Bochner VectorField

local instance intrinsicSectionBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance intrinsicSectionDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local instance intrinsicSectionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H K : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B E P.f} {Ω : Subfibrations.TwoForm (B × E) X}

/-- The harmonic bundle on the actual vertical tangent pullback
for every simultaneous section, in one induced complex atlas. -/
def IntrinsicHarmonic (g : FiberwiseKahlerMetric P) (A : AlmostConnection P)
    (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (K : RealConnection B E P.f) : Prop :=
  ∃ (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
      (hθ : (Graphs.realHiggs P θ).Integrable C.toCover),
    ∀ (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ),
      IsFlat u K → HarmonicPullback g A D θ θbar K C hC hθ u hu

variable [PreconnectedSpace Y]

/-- It suffices for the real generators to preserve the fiber form.
The holomorphic atlas and all the frame equations are consequences. -/
theorem harmonic_section_intrinsic
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (r : RelativePair H θ θbar) (hp : PreservesFiberForm g H)
    (hk : SymplecticGenerators g θ θbar)
    (hf : RealChart.Flat (totalConnection P H θ θbar r.conjugate))
    (hg : PseudoFlat H θ) :
    IntrinsicHarmonic g A D θ θbar (totalConnection P H θ θbar r.conjugate) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  obtain ⟨hA,hD,hgen⟩ := (RelativePair.lifts_iff ha hd).mp r
  obtain ⟨C,hC⟩ := Graphs.DolbeaultModel.base_atlas P D (hg.bracketClosed hd hD)
  have hθ := harmonic_integrable r hd hf hg C hC
  have hK := totalConnection_spec P H A D θ θbar r.conjugate ha hd
  exact ⟨C,hC,hθ,fun _ hu hflat =>
    (harmonic_of_symplectic ha hd hA hD hp hgen hk hK hf C hC hθ hu hflat).harmonic⟩

/-- Theorem 4.28 with a real form of fiberwise symmetries. Neither a
chosen conjugate field nor any Hamiltonian potentials are required. -/
theorem harmonic_section_real_form
    (r : RealFormData P θ)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hp : PreservesFiberForm g H) (hk : ∀ s, ∀ Z ∈ r.k s, SymplecticField g s Z)
    (hf : RealChart.Flat (totalConnection P H θ r.conjugate r.smooth))
    (hg : PseudoFlat H θ) :
    IntrinsicHarmonic g (RealConnection.quotientPartial P H) (RealConnection.quotientDbar P H)
      θ r.conjugate (totalConnection P H θ r.conjugate r.smooth) :=
  harmonic_section_intrinsic (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H)
    (r.relative ha hd) hp (fun s b => hk s _ (r.intrinsic_mem s b)) hf hg

/-- The parallel-operator formulation uses only the vertical comoment
law, the generator domain and preservation of the fiber form. -/
theorem harmonic_section_parallel (d : ParallelOperators g H θ θbar m) :
    IntrinsicHarmonic g (RealConnection.quotientPartial P H) (RealConnection.quotientDbar P H)
      θ θbar (totalConnection P H θ θbar d.conjugate) :=
  harmonic_section_intrinsic (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H)
    d.toRelativePair d.preserves (symplectic_of_comoment (H := H) d.conjugate d.domain d.vertical)
    d.flat d.pseudo

/-- A closed coupling extension and a comoment provide every metric
hypothesis of the simultaneous-section theorem. -/
theorem harmonic_section_geometry (d : ComomentGeometry g H θ θbar m Ω)
    (hf : RealChart.Flat (totalConnection P H θ θbar d.conjugate)) (hg : PseudoFlat H θ) :
    IntrinsicHarmonic g (RealConnection.quotientPartial P H) (RealConnection.quotientDbar P H)
      θ θbar (totalConnection P H θ θbar d.conjugate) :=
  harmonic_section_parallel (d.toParallelOperators hf hg)

end NonlinearBKNMorphism.HarmonicMetric
