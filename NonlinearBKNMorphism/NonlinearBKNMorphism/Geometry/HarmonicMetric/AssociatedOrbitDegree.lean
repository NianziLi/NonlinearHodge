import NonlinearBKNMorphism.Geometry.HarmonicMetric.AssociatedLineDegree
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionTopology
import NonlinearBKNMorphism.Geometry.KahlerFibrations.AssociatedOrbitQuotient

/-!
# Example 3.7 from the principal charts

The complex manifold of orbits, its real reduction description and the
polarizing line are constructed together. No prior associated quotient
or relative extension of the fiber form is assumed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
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

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]

  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℂ,E) ⊤ Y]
  (ha : MDifferentiable ((𝓘(ℂ,H.model)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
    (fun p : H.carrier × Y => p.1 • p.2))
  (i : WeakReduction π J K W R)
local notation "B" => S.model
local notation "A" => S.model × E

open Graphs.Hamiltonian


local instance orbitBase : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance orbitDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [Nonempty Y]


open Topology
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

local instance orbitReal : IsManifold 𝓘(ℝ,E) ∞ Y := realAtlasOfComplex E Y

variable {Ω : TwoForm E Y} [LieGroup 𝓘(ℝ,K) ∞ J] [CompactSpace J] [T2Space J]
  [IsManifold 𝓘(ℝ,W) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
  (hs : i.split)
  [CompactSpace Y] (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω) (hc : ClosedTwo Ω)
  {n : ℕ} (hn : 0 < n) (M : Bochner.Line.Atlas E Y)
  (hM : Bochner.Line.Atlas.FrameIso ((Model.atlas Ω hΩ).tensorPower n) M)
  (hclass : ExactTwo (Ω - M.c₁))
  (hinv : ∀ (k : J) y v w, val Ω (i.hom k • y)
      ![D E E (fun t => i.hom k • t) y v,D E E (fun t => i.hom k • t) y w] = val Ω y ![v,w])
  [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier] [CompactSpace S.carrier] [Nonempty S.carrier]
  (ΩS : TwoForm S.model S.carrier) (hΩS : Subfibrations.Hermitian (baseComplex S.model S.carrier) ΩS)


include ha hs hΩ hc hn hM hclass hinv in
/-- The associated-bundle conclusion of Example 3.7, constructed from a
holomorphic action and the principal bundle with a compact real form. -/
theorem associated_orbit_degree (hdim : 0 < Module.finrank ℂ B)
    (hclosed : ClosedPowerOn ΩS (Module.finrank ℂ B - 1)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (S.model × E) X)
      (_ : T2Space X) (_ : SecondCountableTopology X) (_ : IsManifold 𝓘(ℂ,A) ⊤ X)
      (_ : IsManifold 𝓘(ℝ,A) ∞ X) (Q : AssociatedQuotient π E A Y X),
      IsQuotientMap Q.q ∧
      (∀ x : X, ∃ (p : X → P.carrier) (y : X → Y),
        ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,P.model) ∞ p x ∧
        ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,E) ∞ y x ∧ ∀ᶠ z in 𝓝 x, Q.q (p z,y z) = z) ∧
      IsQuotientMap (reducedProjection Q i) ∧
      (∀ r r' y y', Q.q (i.inc r,y) = Q.q (i.inc r',y') ↔
        ∃ k : J, r' = i.bundle.act (r,k) ∧ y = i.hom k • y') ∧
      IsProperMap Q.f ∧ CompactSpace X ∧
    ∃ (F : ComplexFiberBundleOver S.model E X S.carrier Y) (base : Q.f = F.f)
      (d : QuotientDbar F) (hd : RealizesDbar F d)
      (g : FiberwiseKahlerMetric F) (L : PrincipalConnection π)
      (L' : PrincipalConnection i.bundle) (H₀ : RealConnection B E F.f),
      Isometric Q i base g Ω ∧
      (∀ r v, L.form (i.inc r) (i.di r v) = i.dhom (L'.form r v)) ∧
      (∀ r v, L.form (i.inc r) v = 0 ↔ v ∈ i.space r) ∧
      (∀ x b, H₀.lift x b = (associatedFamily Q L x).val b) ∧
      ∃ (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth)
        (N : Bochner.Line.Atlas (S.model × E) X),
        N.U = (fun x => (C.atPoint x).e.source) ∧
        (∀ j k x, N.g j k x = jacobian C j k x ^ n) ∧
        LineQuotient.Associated Q hM N ∧
        (Nontrivial E → ¬ ExactTwo N.c₁) ∧
        SmoothTwo N.c₁ ∧ ClosedTwo N.c₁ ∧ TypeEleven (baseComplex A X) N.c₁ ∧
        ExactTwo (N.c₁ - (n : ℝ) • (detAtlas C hC hd g).c₁) ∧
        Restricts Q i Ω N.c₁ ∧
        Induces g H₀ (fun x => bilinear (val N.c₁ x)) ∧ PreservesFiberForm g H₀ ∧
        Reduction.Symplectic F.f (fun x b => H₀.lift x b) N.c₁ ∧
        ∀ (D : BaseCover (dolbeaultJ F d)) (hD : D.toCover.Smooth) (k : FiberwiseKahlerMetric F)
          (u : SmoothSection B E F.f),
          wedgeDegree ΩS hΩS (sectionForm u (fun x => bilinear (val N.c₁ x))) =
            (n : ℝ) * tangentDegree D hD hd k ΩS hΩS u := by

  have ha' : ContMDiff ((𝓘(ℂ,H.model)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞
      (fun p : H.carrier × Y => p.1 • p.2) := by
    let : ChartedSpace (H.model × E) (H.carrier × Y) :=
      prodChartedSpace H.model H.carrier E Y
    let : IsManifold 𝓘(ℂ,H.model × E) 1 (H.carrier × Y) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod H.carrier Y
    rw [← modelWithCornersSelf_prod] at ha ⊢
    exact holomorphic_smooth ha
  choose O σ τ h using π.frames
  let D : AssociatedCharts π E Y := ⟨ha',O,σ,τ,fun j => (h j).1,fun j => (h j).2.1,
    fun j => (h j).2.2.1,fun j => (h j).2.2.2⟩
  let : IsManifold 𝓘(ℂ,A) ⊤ D.Total := D.manifold_complex
  let : IsManifold 𝓘(ℝ,A) ∞ D.Total := realAtlasOfComplex A D.Total
  have hp := associated_proper D.associated i
  have ht : CompactSpace D.Total := by
    constructor
    simpa only [preimage_univ] using hp.isCompact_preimage isCompact_univ
  exact ⟨D.Total,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,D.associated,D.quotient_map,D.representatives,
    reduced_quotient D.associated i,same_representative D.associated i,hp,ht,
    associated_line_degree D.associated i hs hΩ hc hn M hM hclass hinv ΩS hΩS hdim hclosed⟩

end NonlinearBKNMorphism.Polarized.Principal
