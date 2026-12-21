import NonlinearBKNMorphism.Geometry.Correspondence.MultiIntegral
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedCriterion

/-!
# The degree criterion for ramified multisections

The same closed two-form on the base works for every holomorphic
projection and smooth lift. Neither the degree nor the flat-to-Higgs
implication uses local inverses of the projection. The last theorem
identifies the correction with the one for ordinary sections and
positive-dimensional immersed families.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.HolomorphicLift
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

universe u v w z t d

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

local instance multiRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance multiRealDimension : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    {ζ : Subfibrations.TwoForm B S} (corr : Corrected c Ω ζ)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    {m : FiberComoment B V P.f} (ρ : CurvatureAction c m)
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "d₀" => factors c hs Ω ζ corr (verticalModel g) ind hf hg


section Lift

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]
    (F : HolomorphicLift (inducedJ P H) D T)
    (ωT : Subfibrations.TwoForm D T)
    (hT : Subfibrations.Hermitian (baseComplex D T) ωT)
    (hn : 0 < Module.finrank ℂ D)
    (hd : ClosedPowerOn ωT (Module.finrank ℂ D - 1))

include ind hf hg ho law par hT hn hd in
/-- Theorem 5.34 for relative dimension zero. The anomaly vanishes
pointwise. No closed extension or correction on the base is needed. -/
theorem flat_to_higgs_of_power (act : FiberAction c m) (flat : F.IsFlat H₀) :
    F.IsHiggs θ₀ := by
  let _ : FiniteDimensional ℝ D := Module.Finite.trans ℂ D
  let _ := Graphs.realBaseSmooth D T
  apply (F.anomaly_of_power c hs hf hg (verticalModel g) ind ωT hT hn hd act law par ho flat).mpr
  rw [F.anomaly_zero (θ := θ₀) (H := H₀) (e := verticalModel g) (unitaryFrame ωT hT)]
  simp

omit [T2Space T] in
include corr ind hf hg ho hn in
/-- The two degree consequences alone use a Hermitian metric on the
source, with no closedness condition on its penultimate power. -/
theorem exterior_inequality :
    let δ := F.exteriorDegree Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0) ∧
      (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  let _ : FiniteDimensional ℝ D := Module.Finite.trans ℂ D
  let _ := Graphs.realBaseSmooth D T
  let f := unitaryFrame ωT hT
  have hu := unitaryFrame_spec ωT hT
  have r := bundle_continuousData P H θ θbar hs (continuousForm_of_smooth ho)
  have h := F.continuous_energies d₀ f r (baseMetric ωT hT) hu
  exact (F.degree_criterion Ω ζ ωT hT d₀ f hu hn h.1 h.2).2

include corr ind hf hg ho law par hn hd in
/-- The two assertions of Theorem 1.11, including ramified projections. -/
theorem exterior_correspondence (act : FiberAction c m) :
    let δ := F.exteriorDegree Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0 ∧ F.IsHiggs θ₀) ∧
      (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  have h := F.exterior_inequality c hs corr ind hf hg ho ωT hT hn
  exact ⟨fun hF => ⟨h.1 hF,
    F.flat_to_higgs_of_power c hs ind hf hg ho law par ωT hT hn hd act hF⟩,h.2⟩

end Lift

/-- The conclusion for arbitrary compact semi-Kähler sources, with
the original projection, the lift and their actual differentials. -/
def AllLifts (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (hs : SmoothConjugateField P θbar)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]
    (q : T → S) (hq : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) q)
    (u : T → X) (hu : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B × V) ∞ u) (hov : P.f ∘ u = q)
    (ωT : Subfibrations.TwoForm D T) (hT : Subfibrations.Hermitian (baseComplex D T) ωT),
    0 < Module.finrank ℂ D → ClosedPowerOn ωT (Module.finrank ℂ D - 1) →
    let F := ofMap (inducedJ P H) q hq u hu hov
    let δ := F.exteriorDegree Ω ζ ωT hT
    let K := shiftedHorizontal P H θ θbar hs
    (F.IsFlat K → δ = 0 ∧ F.IsHiggs (realHiggs P θ)) ∧
    (F.IsHiggs (realHiggs P θ) → 0 ≤ δ ∧ (F.IsFlat K ↔ δ = 0))

include corr ind hf hg ho law par in
theorem all_lifts (act : FiberAction c m) : AllLifts H θ hs Ω ζ := by
  intro D _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ q hq u hu hov ωT hT hn hd
  exact exterior_correspondence c hs corr ind hf hg ho law par
    (ofMap (inducedJ P H) q hq u hu hov) ωT hT hn hd act

variable [ConnectedSpace Y]

include ind hf hg ho hc ρ law par in
/-- One closed correction for all multisections of the given bundle. -/
theorem multisections_of_action :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected c Ω η ∧
      AllLifts H θ hs Ω η := by
  have orth : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
      Global.val Ω x ![H.lift x a,v] = 0 := fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  obtain ⟨η,⟨hη,cl,corrected⟩,uniq⟩ :=
    bundle_minimal_closed ρ.represents law par ho hc orth
  exact ⟨η,⟨hη,cl,corrected,all_lifts c hs corrected ind hf hg ho law par ρ.toFiberAction⟩,
    fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1⟩⟩

variable [CompactSpace S]
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

include ind hf hg ho hc ρ law par hS hn hd in
/-- A common correction in the section, multisection and immersed
submersion cases. The section clause uses the actual quotient operator. -/
theorem sections_and_families_of_action
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected c Ω η ∧
      AllLifts H θ hs Ω η ∧ ImmersedFamily.AllImmersed g H θ hs Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  obtain ⟨η,⟨hη,cl,corrected,rest⟩,uniq⟩ :=
    ImmersedFamily.sections_and_immersed_of_action c hs ind hf hg ho hc ρ law par ωS hS hn hd A D hA hD
  exact ⟨η,⟨hη,cl,corrected,all_lifts c hs corrected ind hf hg ho law par ρ.toFiberAction,rest⟩,
    fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1,hξ.2.2.2.2⟩⟩

end NonlinearBKNMorphism.Subfibrations.HolomorphicLift
