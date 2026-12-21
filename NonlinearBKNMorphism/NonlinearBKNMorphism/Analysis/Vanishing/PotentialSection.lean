import NonlinearBKNMorphism.Analysis.Vanishing.IntrinsicMaximum
import NonlinearBKNMorphism.Analysis.Bochner.InducedMetric
import NonlinearBKNMorphism.Analysis.Bochner.GlobalEnergy

/-!
# Potential identity and rigidity for an integrable Dolbeault operator

The smooth integrable atlas determines the complex structure used by
the exterior differential. The pullback, local unitary frames and all
trace identities are consequences of the geometric hypotheses.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.PotentialSection

open Bochner Coupling.Global Sections Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {d : QuotientDbar P}
  {φ : X → ℝ} {Ω : Subfibrations.TwoForm B S}
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- The i∂∂̄ form of the integrable quotient operator. -/
def form (P : ComplexFiberBundleOver B V X S Y) (d : QuotientDbar P) (φ : X → ℝ) :
    Subfibrations.TwoForm (B × V) X :=
  potentialForm (Graphs.dolbeaultJ P d).endomorphism φ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {C : Cover (Graphs.dolbeaultJ P d).endomorphism F} (hC : C.Smooth)
    (hφ : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ φ)
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    (hW : Induces g H (fun x => bilinear (val (form P d φ) x)))
    {u : SmoothSection B V P.f} (hu : ∀ s, dbar P u d s = 0)

local notation "ωφ" => form P d φ
local notation "Wφ" => (fun x => bilinear (val ωφ x))
local notation "frΩ" => unitaryFrame Ω hΩ

include hC hφ in
theorem exact_form : ExactTwo ωφ := potentialForm_exact hC hφ

include hC hφ in
theorem typeEleven : Subfibrations.TypeEleven (quotientJ P d) ωφ :=
  potentialForm_type (A := quotientJ P d) hC hφ

include hC hφ hu in
/-- The pullback of i∂∂̄φ is i∂∂̄ of the section potential.
This holds before imposing any positivity on the fibers. -/
theorem pull_primitive :
    PrimitiveOf (potentialOne (Subfibrations.complexJ B S).J (φ ∘ u.map))
      (Subfibrations.pullTwo B u.map ωφ) := by
  apply primitive_pull (J := (Graphs.dolbeaultJ P d).endomorphism)
    (potentialOne_primitive hC hφ) hφ u.smooth
  exact (dbar_zero_iff_commutes P u d).mp hu

include hC hφ hu in
theorem pull_identity (s : S) :
    val (Subfibrations.pullTwo B u.map ωφ) s =
      (1/2 : ℝ) • val (Subfibrations.ddc B (φ ∘ u.map)) s :=
  primitive_ddc (pull_primitive hC hφ hu) (hφ.comp u.smooth) s

include hC hφ hW in
theorem horizontal (hu' : IsFlat u H) : ∀ s, dbar P u d s = 0 :=
  (holomorphicSection_iff_dbar u H d (hW.dbar (typeEleven hC hφ))).mp
    (horizontal_holomorphic u H hu')

include hC hφ hW hu in
/-- Lemma 3.8. Both traces use the same Hermitian metric. -/
theorem identity (s : S) :
    hermitianLaplacian hΩ (φ ∘ u.map) s =
      partialSq g u H (frΩ s) s + horizontalTrace (P := P) H Wφ frΩ (u.map s) := by
  have hh := (holomorphicSection_iff_dbar u H d (hW.dbar (typeEleven hC hφ))).mpr hu
  rw [hermitianLaplacian_eq hΩ (hφ.comp u.smooth) (pull_primitive hC hφ hu),
    ← holomorphic_trace_identity g u H Wφ frΩ hW hh]
  apply congrArg (contraction (frΩ s))
  funext a b
  exact val_pull u.map ωφ s a b

variable [CompactSpace S] [ConnectedSpace S]

include hC hφ hW hu in
/-- Theorem 3.10. Nonnegativity is needed only on the given section. -/
theorem rigidity (hq : ∀ s, 0 ≤ horizontalTrace (P := P) H Wφ frΩ (u.map s)) :
    (∃ a, ∀ s, φ (u.map s) = a) ∧ IsFlat u H ∧
      Set.range u.map ⊆ (horizontalTrace (P := P) H Wφ frΩ) ⁻¹' {0} := by
  have hi := identity hΩ hC hφ hW hu
  obtain ⟨a,ha⟩ := hermitianLaplacian_constant hΩ (hφ.comp u.smooth) (fun s => by
    rw [hi]
    exact add_nonneg (partialSq_nonneg g u H _ s) (hq s))
  have hz (s : S) : partialSq g u H (frΩ s) s = 0 ∧
      horizontalTrace (P := P) H Wφ frΩ (u.map s) = 0 := by
    have h := (hi s).symm.trans (hermitianLaplacian_const hΩ ha s)
    exact (add_eq_zero_iff_of_nonneg (partialSq_nonneg g u H _ s) (hq s)).mp h
  have hh := (holomorphicSection_iff_dbar u H d (hW.dbar (typeEleven hC hφ))).mpr hu
  refine ⟨⟨a,ha⟩, (horizontal_iff_zero g u H frΩ hh).mpr (fun s => (hz s).1), ?_⟩
  rintro _ ⟨s,rfl⟩
  exact (hz s).2

include hC hφ hW in
theorem no_section (hq : ∀ x, 0 < horizontalTrace (P := P) H Wφ frΩ x) :
    ¬ ∃ u : SmoothSection B V P.f, ∀ s, dbar P u d s = 0 := by
  rintro ⟨u,hu⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have hz := (rigidity hΩ hC hφ hW hu (fun _ => (hq _).le)).2.2
  exact (hq (u.map s)).ne' (hz ⟨s,rfl⟩)

include hC hφ in
/-- Theorem 1.2(i), with the form, metric, lift, and both traces
constructed from the data. The connection works for all sections. -/
theorem vanishing (hp : SymplecticLift.Positive P ωφ) :
    ∃ (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f),
      Induces g H Wφ ∧ PreservesFiberForm g H ∧
      (∀ u : SmoothSection B V P.f, (∀ s, dbar P u d s = 0) →
        (∀ s, hermitianLaplacian hΩ (φ ∘ u.map) s =
          partialSq g u H (frΩ s) s + horizontalTrace (P := P) H Wφ frΩ (u.map s)) ∧
        ((∀ s, 0 ≤ horizontalTrace (P := P) H Wφ frΩ (u.map s)) →
          (∃ a, ∀ s, φ (u.map s) = a) ∧ IsFlat u H ∧
          Set.range u.map ⊆ (horizontalTrace (P := P) H Wφ frΩ) ⁻¹' {0})) ∧
      (∀ u : SmoothSection B V P.f, IsFlat u H → ∀ s, dbar P u d s = 0) ∧
      ((∀ x, 0 < horizontalTrace (P := P) H Wφ frΩ x) →
        ¬ ∃ u : SmoothSection B V P.f, ∀ s, dbar P u d s = 0) := by
  have he := exact_form hC hφ
  obtain ⟨g,H,hW,hP⟩ := SymplecticLift.closed_induces d he.smooth he.closed (typeEleven hC hφ) hp
  exact ⟨g,H,hW,hP,fun _ hu => ⟨identity hΩ hC hφ hW hu, rigidity hΩ hC hφ hW hu⟩,
    fun _ => horizontal hC hφ hW, no_section hΩ hC hφ hW⟩

end NonlinearBKNMorphism.Vanishing.PotentialSection
