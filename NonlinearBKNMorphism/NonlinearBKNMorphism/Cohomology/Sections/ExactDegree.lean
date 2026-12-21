import NonlinearBKNMorphism.Cohomology.Sections.FramePrimitive
import NonlinearBKNMorphism.Cohomology.Sections.ExactForms
import NonlinearBKNMorphism.Cohomology.Sections.TwoFormDegree
import NonlinearBKNMorphism.Analysis.Bochner.WedgeSections

/-!
# Exact differential forms and degrees of sections

On a compact Hermitian manifold with d(Ω^(n−1)) = 0, integration
against Ω^(n−1) annihilates exact two-forms. The result applies to the
pullback of any exact two-form by a smooth section, and to differences
of representatives on the total space or on the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

section Base

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))

local instance exactBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance exactReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

include hn hd in
/-- The de Rham differential of a global one-form pairs trivially with
the closed penultimate power. -/
theorem twoDegree_exact {α : Subfibrations.TwoForm B S} (ha : ExactTwo α) :
    twoDegree Ω hΩ α = 0 := by
  obtain ⟨η,hη⟩ := ha
  unfold twoDegree
  rw [wedgeDegree_eq_degree hΩ hn]
  let g := baseMetric Ω hΩ
  rw [MetricTensor.volume_basis g (Module.finBasis ℝ B) _ (realReference B)]
  have hu := unitaryFrame_spec Ω hΩ
  have h := closedPower_of_plots hΩ hu (realReference B) hn hd
  apply stokes_in_frame (powerFrameCharts hΩ hu (realReference B) hn h) η α
  intro c ci y hy
  obtain ⟨hs,he⟩ := hη.plot c.open_target ci y hy
  exact ⟨hs.of_le (by simp),he⟩

include hn hd in
/-- Lemma 3.5 for fixed base form and an exact change of representative. -/
theorem twoDegree_eq_of_exact_sub {α β : Subfibrations.TwoForm B S}
    (hα : Subfibrations.SmoothTwo α) (hβ : Subfibrations.SmoothTwo β)
    (he : ExactTwo (α - β)) : twoDegree Ω hΩ α = twoDegree Ω hΩ β := by
  have h := twoDegree_exact Ω hΩ hn hd he
  rwa [twoDegree_sub Ω hΩ hn hα hβ, sub_eq_zero] at h

end Base

universe u v w z


open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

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
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)

open Graphs.Hamiltonian

local instance exactSectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance exactSectionReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => wedgeVolume Ω hΩ
local notation "W" => (fun x => bilinear (Global.val ωX x))
local notation "fr" => unitaryFrame Ω hΩ


variable (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))

omit [CompactSpace S] in
/-- The real exterior degree of the section is computed on its ordinary
pullback of the ambient two-form. -/
theorem section_degree_eq_twoDegree :
    wedgeDegree Ω hΩ (sectionForm u W) = twoDegree Ω hΩ (Subfibrations.pullTwo B u.map ωX) := by
  unfold twoDegree
  congr 1
  funext s a b
  rw [val_pull]
  rfl

include hn hd in
/-- Remark 3.13. No holomorphicity or relative positivity is needed. -/
theorem section_degree_exact (he : ExactTwo ωX) : wedgeDegree Ω hΩ (sectionForm u W) = 0 := by
  rw [section_degree_eq_twoDegree (P := P) u ωX Ω hΩ]
  exact twoDegree_exact Ω hΩ hn hd (he.pull u.smooth)

include hn hd in
/-- Lemma 3.5 with an exact difference of the pullbacks. The two
ambient forms and the two sections may change simultaneously. -/
theorem section_degree_eq_of_exact_sub (v : SmoothSection B V P.f)
    (τ : Subfibrations.TwoForm (B × V) X) (hs : Subfibrations.SmoothTwo ωX)
    (ht : Subfibrations.SmoothTwo τ)
    (he : ExactTwo (Subfibrations.pullTwo B u.map ωX - Subfibrations.pullTwo B v.map τ)) :
    wedgeDegree Ω hΩ (sectionForm u W) =
      wedgeDegree Ω hΩ (sectionForm v (fun x => bilinear (val τ x))) := by
  rw [section_degree_eq_twoDegree (P := P) u ωX Ω hΩ, section_degree_eq_twoDegree (P := P)]
  exact twoDegree_eq_of_exact_sub Ω hΩ hn hd (hs.pull u.smooth) (ht.pull v.smooth) he

include hn hd in
/-- Example 3.7. The form χ can be any smooth Chern–Weil representative
of the vertical tangent class. The comparison takes place on the total
space before pulling back along the section. -/
theorem section_degree_vertical_class (χ : Subfibrations.TwoForm (B × V) X)
    (η : Subfibrations.TwoForm B S) (c : ℝ) (hs : Subfibrations.SmoothTwo ωX)
    (hχ : Subfibrations.SmoothTwo χ) (hη : Subfibrations.SmoothTwo η)
    (he : ExactTwo (ωX - (c • χ + Subfibrations.pullTwo (B × V) P.f η))) :
    wedgeDegree Ω hΩ (sectionForm u W) =
      c * wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val χ x))) +
        twoDegree Ω hΩ η := by
  rw [section_degree_eq_twoDegree (P := P) u ωX Ω hΩ, section_degree_eq_twoDegree (P := P), add_comm,
    ← twoDegree_addScaled Ω hΩ hn hη (hχ.pull u.smooth) c]
  apply twoDegree_eq_of_exact_sub Ω hΩ hn hd (hs.pull u.smooth)
    (hη.addScaled (hχ.pull u.smooth) c)
  have h := he.pull u.smooth
  have hp : Subfibrations.pullTwo B u.map (ωX - (c • χ + Subfibrations.pullTwo (B × V) P.f η)) =
      Subfibrations.pullTwo B u.map ωX - (η + c • Subfibrations.pullTwo B u.map χ) := by
    funext s
    apply two_ext (A := B)
    intro a b
    have hr (v : B) : D (B × V) B P.f (u.map s) (D B (B × V) u.map s v) = v :=
      du_right u P.smooth s v
    let L := D B (B × V) u.map s
    change val (Subfibrations.pullTwo B u.map
        (ωX - (c • χ + Subfibrations.pullTwo (B × V) P.f η))) s ![a,b] =
      val (Subfibrations.pullTwo B u.map ωX) s ![a,b] -
        (val η s ![a,b] + c * val (Subfibrations.pullTwo B u.map χ) s ![a,b])
    rw [val_pull, val_pull, val_pull]
    change val ωX (u.map s) ![L a,L b] - (c * val χ (u.map s) ![L a,L b] +
        val (Subfibrations.pullTwo (B × V) P.f η) (u.map s) ![L a, L b]) = _
    have hr' (v : B) : D (B × V) B P.f (u.map s) (L v) = v := hr v
    rw [val_pull, hr', hr', u.right, add_comm]
  rwa [hp] at h

include hn hd in
/-- Combining Remark 3.13 with Theorem 3.12, for any holomorphic
section the energy cancels the horizontal trace integral. If the trace
is nonnegative, the section is horizontal and lies in its zero set. -/
theorem exact_degree_obstruction (he : ExactTwo ωX)
    (D : QuotientDbar P) (hD : InducesDbar P H D) (ind : Induces g H W)
    (hu : ∀ s, dbar P u D s = 0) :
    (∫ s, partialSq g u H (fr s) s ∂vol) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂vol) = 0 ∧
    ((∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0}) := by
  have h := wedge_degree_obstruction g u H ωX Ω hΩ hn D hD ind he.smooth hu
  have hz := section_degree_exact (P := P) u ωX Ω hΩ hn hd he
  exact ⟨h.1.trans (by rw [hz,mul_zero]),fun hp => ((h.2.1 hp).2).mp hz⟩

end NonlinearBKNMorphism.Bochner

