import NonlinearBKNMorphism.Geometry.Correspondence.MultiCriterion
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedCriterion
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectedBase
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionBase

/-!
# The submersion case of Theorem 1.11

Here the semi-Kähler hypothesis is imposed on the immersed source.
A closed positive bivector density on the base is obtained by local
integration over the fibers. The resulting integration frames are
sufficient for the horizontal Stokes argument in every base dimension.
The degree uses the original form on the source.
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

local instance sourceCriterionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance sourceCriterionDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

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

include corr ind hf hg ho hc ρ law par in
theorem exterior_of_source
    (hn : 0 < Module.finrank ℂ (B × W))
    (hd : ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1)) :
    let δ := F.exteriorDegree θ₀ H₀ (verticalModel g) Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0 ∧ F.IsHiggs θ₀) ∧
    (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  have : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let _ := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  let _ := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  have hp := P.smooth.comp F.smooth
  have onto (x : T) : Function.Surjective (Global.D (B × W) B (P.f ∘ F.u) x) := by
    intro b
    obtain ⟨v,hv⟩ := F.onto x b
    exact ⟨v,(F.projection x v).symm.trans hv⟩
  have hol (x : T) (v : B × W) : Global.D (B × W) B (P.f ∘ F.u) x (Complex.I • v) =
      Complex.I • Global.D (B × W) B (P.f ∘ F.u) x v := by
    exact (F.projection x _).symm.trans ((map_smul (F.π x) Complex.I v).trans
      (congrArg (fun b : B => Complex.I • b) (F.projection x v)))
  obtain ⟨σ,A,hA,jac,⟨q⟩⟩ := tensor_of_submersion hT hn hd hp F.surj onto hol
  have fc := q.frameCharts jac hA
  let n := Module.finrank ℂ (B × W)
  let f := unitaryFrame ωT hT
  have hu := unitaryFrame_spec ωT hT
  let G := baseMetric ωT hT
  let r := bundle_continuousData P H θ θbar hs (continuousForm_of_smooth ho)
  have h := F.continuous_energies d₀ f r G hu
  let b := Module.finBasis ℝ (B × W)
  let _ := G.locallyFinite b n
  let _ := G.openPos b n
  dsimp only
  rw [F.exteriorDegree_eq θ₀ H₀ (verticalModel g) Ω ζ ωT hT hn f hu, wedgeVolume_eq_metric hT]
  have z := F.degree_criterion d₀ f (G.volume b n) hn h.1 h.2
  exact ⟨fun flat => ⟨z.2.1 flat, flat_to_higgs_of_balance c hs corr ind hf hg ho hc ρ law par
    F fc hA.forward flat⟩,z.2.2⟩

end HermitianSource

end Family

/-- Both conclusions of Theorem 1.11, simultaneously for all compact
immersed submersions and every semi-Kähler form on their sources. The
same correction on the base is used for all relative dimensions. -/
def AllSemiKahlerImmersed (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (hs : SmoothConjugateField P θbar)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [T2Space T] [SecondCountableTopology T] [CompactSpace T]
    [MeasurableSpace (B × W)] [BorelSpace (B × W)] [MeasurableSpace T] [BorelSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT),
    0 < Module.finrank ℂ (B × W) → ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1) →
    let δ := F.exteriorDegree (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (verticalModel g) Ω ζ ωT hT
    let K := shiftedHorizontal P H θ θbar hs
    (F.IsFlat K → δ = 0 ∧ F.IsHiggs (realHiggs P θ)) ∧
    (F.IsHiggs (realHiggs P θ) → 0 ≤ δ ∧ (F.IsFlat K ↔ δ = 0))

variable [ConnectedSpace Y]

include ind hf hg ho hc ρ law par in
/-- The correction is chosen before the source and its metric. -/
theorem semiKahler_immersed :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected c Ω η ∧
      AllSemiKahlerImmersed g H θ hs Ω η := by
  have orth : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
      Global.val Ω x ![H.lift x a,v] = 0 := fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  obtain ⟨η,⟨hη,cl,corrected⟩,uniq⟩ :=
    bundle_minimal_closed ρ.represents law par ho hc orth
  refine ⟨η,⟨hη,cl,corrected,?_⟩,fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1⟩⟩
  intro W _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ F ωT hT hn hd
  let _ := Graphs.realBaseSmooth (B × W) T
  exact exterior_of_source c hs corrected ind hf hg ho hc ρ law par F ωT hT hn hd


include ind hf hg ho hc ρ law par in
/-- Theorem 1.11 with one correction for both kinds of projection.
For the first clause the projection may ramify. In both clauses the
closed-power condition belongs to the source. -/
theorem subfibration_correspondence :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected c Ω η ∧
      HolomorphicLift.AllLifts H θ hs Ω η ∧ AllSemiKahlerImmersed g H θ hs Ω η := by
  obtain ⟨η,⟨hη,cl,corrected,himm⟩,uniq⟩ :=
    semiKahler_immersed c hs ind hf hg ho hc ρ law par
  exact ⟨η,⟨hη,cl,corrected,
    HolomorphicLift.all_lifts c hs corrected ind hf hg ho law par ρ.toFiberAction,himm⟩,
    fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1,hξ.2.2.2.2⟩⟩

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
