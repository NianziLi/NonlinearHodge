import NonlinearBKNMorphism.Geometry.Correspondence.ExteriorSectionsAll
import NonlinearBKNMorphism.Geometry.Correspondence.FamiliesAll
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedRelativeAll

/-!
# A common correction over a semi-Kähler base of arbitrary dimension

When the base has dimension zero an immersion can still have a
positive-dimensional source. In this case the vanishing of the degree
uses the degree criterion for the normal energy on that source.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily
open MeasureTheory Graphs Graphs.Hamiltonian Bochner
open Coupling Sections SmoothMorphism Transgression Coupling.Global
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z t

variable {B V R : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

local instance allImmersedRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance allImmersedRealDimension : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    {ζ : Subfibrations.TwoForm B S} (corr : Corrected c Ω ζ)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (ho : SmoothTwo Ω)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "d₀" => factors c hs Ω ζ corr (verticalModel g) ind hf hg

section Family

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [IsManifold 𝓘(ℝ,B × W) ∞ T] [T2Space T] [CompactSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)

section HermitianSource

variable [SecondCountableTopology T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [MeasurableSpace (B × W)] [BorelSpace (B × W)] [MeasurableSpace T] [BorelSpace T]
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT)

include corr ind hf hg ho in
/-- A zero-dimensional base does not require a zero-dimensional source. -/
theorem exterior_correspondence_of_empty_base (hz : Module.finrank ℂ B = 0) :
    let δ := F.exteriorDegree θ₀ H₀ (verticalModel g) Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0 ∧ F.IsHiggs θ₀) ∧
    (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  let _ := (Module.Finite.trans (R := ℝ) ℂ W : FiniteDimensional ℝ W)
  let n := Module.finrank ℂ (B × W)
  have he := F.higgs_of_empty_base hz θ₀
  by_cases hdT : 0 < n
  · let f := unitaryFrame ωT hT
    have hu := unitaryFrame_spec ωT hT
    let G := baseMetric ωT hT
    let r := bundle_continuousData P H θ θbar hs (continuousForm_of_smooth ho)
    have h := F.continuous_energies d₀ f r G hu
    let b := Module.finBasis ℝ (B × W)
    let _ := G.locallyFinite b n
    let _ := G.openPos b n
    dsimp only
    rw [F.exteriorDegree_eq θ₀ H₀ (verticalModel g) Ω ζ ωT hT hdT f hu, wedgeVolume_eq_metric hT]
    have k := F.degree_criterion d₀ f (G.volume b n) hdT h.1 h.2
    exact ⟨fun flat => ⟨k.2.1 flat,he⟩,k.2.2⟩
  have hδ := F.exterior_empty (Nat.eq_zero_of_not_pos hdT) θ₀ H₀ (verticalModel g) Ω ζ ωT hT
  exact ⟨fun _ => ⟨hδ,he⟩,fun _ =>
    ⟨le_of_eq hδ.symm,fun _ => hδ,fun _ => F.flat_of_empty_base hz H₀⟩⟩

end HermitianSource
end Family
end NonlinearBKNMorphism.Subfibrations.ImmersedFamily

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
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}


open Subfibrations
set_option maxHeartbeats 1000000
namespace UnifiedCharts
local instance sectionFamilyAllDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance sectionFamilyAllReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

variable (q : UnifiedCharts.{u,v,w,z,j} g H θ θbar F)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    [ConnectedSpace Y]

variable [CompactSpace S]
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

include ind ho hc hS hd in
/-- A common correction in the section, multisection and immersed
submersion cases. The section clause uses the actual quotient operator. -/
theorem sections_and_familiesAll
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected q.presentation Ω η ∧
      HolomorphicLift.AllLiftsAny H θ q.conjugate Ω η ∧ ImmersedFamily.AllImmersed g H θ q.conjugate Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar q.conjugate) ↔
        IsHiggsSection P u D θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  by_cases hn : 0 < Module.finrank ℂ B
  · simpa only [HolomorphicLift.allLiftsAny_iff] using
      q.sections_and_families ind ho hc ωS hS hn hd A D hA hD
  have hz := Nat.eq_zero_of_not_pos hn
  have orth : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
      Global.val Ω x ![H.lift x a,v] = 0 := fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  have law := (relativeLaw_iff ind).mp q.vertical
  obtain ⟨η,⟨hη,cl,corrected⟩,uniq⟩ :=
    bundle_minimal_closed q.action.represents law q.parallel ho hc orth
  refine ⟨η,⟨hη,cl,corrected,?_,?_,?_⟩,fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1⟩⟩
  · apply HolomorphicLift.allLiftsAny_iff.mpr
    exact HolomorphicLift.all_lifts q.presentation q.conjugate corrected ind q.flat q.higgs ho law
      q.parallel q.action.toFiberAction
  · intro W _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ U ωT hT
    let _ := Graphs.realBaseSmooth (B × W) T
    exact ImmersedFamily.exterior_correspondence_of_empty_base q.presentation q.conjugate
      corrected ind q.flat q.higgs ho U ωT hT hz
  intro u
  exact ⟨fun _ => ⟨higgs_of_empty u hz D θ,wedgeDegree_empty hz ωS hS _⟩,
    fun _ => flat_of_empty u _ hz⟩

end UnifiedCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
