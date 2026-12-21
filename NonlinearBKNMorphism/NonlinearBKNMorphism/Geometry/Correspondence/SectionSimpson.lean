import NonlinearBKNMorphism.Geometry.Correspondence.SectionCorrespondence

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
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance signedFanoSectionRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance signedFanoSectionRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance signedFanoSectionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {K : RealConnection B E P.f} {u : SmoothSection B E P.f}

variable {C : Graphs.BaseCover (Graphs.dolbeaultJ P D)} {hC : C.toCover.Smooth}

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    {Ω : Subfibrations.TwoForm B S}
    {hΩ : Subfibrations.Hermitian (baseComplex B S) Ω}

theorem FanoConclusion.section_simpson (hc : FanoConclusion g A D θ θbar K C hC hΩ)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hu : IsHiggsSection P u D θ) (hf : IsFlat u K) :
    SectionSimpson g A D θ θbar K C hC hθ u hu := by
  obtain ⟨hA,hD,F,h,hs,hm,_,hp⟩ := (hc u).2 hf
  exact SectionSimpson.of_centered hθ hu hA hD F h hs hm fun i s hi => (hp i s hi).2

end NonlinearBKNMorphism.HarmonicMetric
