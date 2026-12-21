import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicCharts
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedRelative

/-!
# Sections, multisections and immersed families in geometric charts

The same fiberwise comoment is used for all of these maps. For a closed
inducing form the correction is a single closed two-form on the base.
It vanishes for the coupling form constructed from the harmonic data.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections TopologicalSpace Global MeasureTheory Bochner
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}


open Subfibrations
attribute [local instance] chartsModule chartsTower
set_option maxHeartbeats 1000000
namespace HarmonicCharts
local instance chartFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance chartFamilyReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

variable (q : HarmonicCharts g H θ θbar U ι)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    [ConnectedSpace Y]

include ind ho hc in
/-- Theorem 1.11 with the semi-Kähler hypothesis on each source. -/
theorem families :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧
      Corrected q.presentation Ω η ∧ HolomorphicLift.AllLifts H θ q.conjugate Ω η ∧
        ImmersedFamily.AllSemiKahlerImmersed g H θ q.conjugate Ω η :=
  ImmersedFamily.subfibration_correspondence q.presentation q.conjugate ind q.flat q.higgs ho hc
    q.action ((relativeLaw_iff ind).mp q.vertical) q.parallel

/-- For the canonical coupling form every family has zero basic correction. -/
theorem normalized_families :
    HolomorphicLift.AllLifts H θ q.conjugate q.coupling 0 ∧
      ImmersedFamily.AllSemiKahlerImmersed g H θ q.conjugate q.coupling 0 := by
  obtain ⟨η,⟨hη,hcη,h₀,h⟩,_⟩ := q.families q.induces q.smooth q.closed
  have he : η = 0 := by
    have z : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
        Global.val q.coupling x ![H.lift x a,v] = 0 :=
      fun x a v hv => q.induces.orthogonal x a ⟨v,hv⟩
    apply (bundle_minimal_of_comoment q.action.represents q.law q.smooth q.closed z).unique
    · exact ⟨hη,h₀⟩
    · refine ⟨?_,q.corrected⟩
      intro n p V hV hp
      have he : onPlot (0 : Subfibrations.TwoForm B S) p = 0 := by ext; rfl
      rw [he]
      exact contDiffOn_const
  exact he ▸ h

variable [CompactSpace S]
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

include ind ho hc hS hn hd in
/-- A common correction in the section, multisection and immersed
submersion cases. The section clause uses the actual quotient operator. -/
theorem sections_and_families
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected q.presentation Ω η ∧
      HolomorphicLift.AllLifts H θ q.conjugate Ω η ∧ ImmersedFamily.AllImmersed g H θ q.conjugate Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar q.conjugate) ↔
        IsHiggsSection P u D θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  exact HolomorphicLift.sections_and_families_of_action q.presentation q.conjugate ind
    q.flat q.higgs ho hc q.action ((relativeLaw_iff ind).mp q.vertical) q.parallel
    ωS hS hn hd A D hA hD

end HarmonicCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
