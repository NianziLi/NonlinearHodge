import NonlinearBKNMorphism.Geometry.Linearization.HiggsTangent

/-!
The section linearization as a holomorphic bundle with Higgs field.
The transported endomorphism-valued form is identified with the unique
one on the original vertical spaces independently of the fiber connection.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved

set_option maxHeartbeats 800000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {D : QuotientDbar P} {θ : AlmostHiggsField P}
  (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


variable (hθ : (realHiggs P θ).Integrable C.toCover)


variable (u : SmoothSection B V P.f) (hu : IsHiggsSection P u D θ)
    {i j : X} {s : S}

local notation "A" => C.product hC
local notation "Z" => C.higgsCharts hC u hθ


local notation "F₀" => C.sectionFrames hC hθ u hu
local notation "Θ" => C.sectionHiggs hC hθ u hu

/-- All three readings of the field agree: relative tangent vectors,
the trivializations of the bundle, and differentiation of the nonlinear
Higgs coefficients. -/
def SectionHiggsStructure : Prop :=
  ContMDiffVectorBundle ∞ V (F₀).core.Fiber IC ∧
  (∀ p s (hs : s ∈ (F₀).source p) (a : P.T10 (u.map s)),
    (F₀).core.localTriv p ⟨s,(F₀).identify s a⟩ = (s,(A (u.map p)).frame hs a)) ∧
  (∃! T : ∀ s : S, B →ₗ[ℂ] Module.End ℂ (P.T10 (u.map s)),
    (Z).Represents T ∧
    (∀ s b c, (T s b).comp (T s c) = (T s c).comp (T s b)) ∧
    (∀ s b a, Θ s b ((F₀).identify s a) = (F₀).identify s (T s b a))) ∧
  (∀ s b c, (Θ s b).comp (Θ s c) = (Θ s c).comp (Θ s b)) ∧
  (∀ i s, s ∈ (Z).dom i → ∀ b, DifferentiableAt ℂ ((Z).matrix i b) ((Z).coord i s)) ∧
  ∀ p s (hs : s ∈ (F₀).source p) b (a : (F₀).core.Fiber s),
    ((F₀).core.localTriv p ⟨s,Θ s b a⟩).2 =
      (Z).matrix (u.map p) ((Z).baseFrame (u.map p) s hs b) ((Z).coord (u.map p) s)
        ((F₀).core.localTriv p ⟨s,a⟩).2

theorem sectionHiggs_structure : C.SectionHiggsStructure hC hθ u hu := by
  refine ⟨(F₀).holomorphic_bundle, fun p s hs a => (F₀).identify_local p s hs a,
    ?_, C.sectionHiggs_commute hC hθ u hu,
    fun _ _ hi => ((Z).matrix_laws hu hi).1, fun p _ => C.sectionHiggs_read hC hθ u hu p⟩
  refine ⟨(Z).globalField hu, ⟨?_, (Z).globalField_commute hu, C.sectionHiggs_apply hC hθ u hu⟩, ?_⟩
  · intro i s hi b a Γ
    rw [(Z).matrix_eq hu hi, (Z).globalField_read hu hi]
  · intro T hT
    funext s
    ext b a : 2
    exact ((F₀).identify s).injective
      ((hT.2.2 s b a).symm.trans (C.sectionHiggs_apply hC hθ u hu s b a))

local instance finiteFiber : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V

/-- No atlas along the section is required as a separate hypothesis. -/
theorem sectionHiggs_of_cover {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    (T : Cover (dolbeaultJ P D).endomorphism G) (hT : T.Smooth)
    (hη : (realHiggs P θ).Integrable T) :
    ∃ (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth),
      R.SectionHiggsStructure hR (hη.changeCover R.toCover) u hu := by
  obtain ⟨R,hR⟩ := baseCover_exists T
  exact ⟨R,hR hT,R.sectionHiggs_structure (hR hT) _ u hu⟩

end NonlinearBKNMorphism.Graphs.BaseCover
