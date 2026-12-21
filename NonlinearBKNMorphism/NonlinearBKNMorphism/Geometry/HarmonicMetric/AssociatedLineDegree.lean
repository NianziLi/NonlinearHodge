import NonlinearBKNMorphism.Geometry.HarmonicMetric.FrameDescent
import NonlinearBKNMorphism.Geometry.HarmonicMetric.NontrivialPolarization

/-!
# The associated linearized line and the degree formula of Example 3.7

Both the associated fiber bundle and its polarizing line come from
the principal quotient. The equality of real classes on the model
determines an extension whose horizontal connection is the prescribed
reduction connection.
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
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
local notation "B" => S.model
local notation "A" => S.model × E

open Graphs.Hamiltonian


local instance lineBase : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance lineDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [Nonempty Y]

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

include hs hΩ hc hn hM hclass hinv in
/-- The last paragraph of Example 3.7 for an associated holomorphic
quotient. The polarizing line admits arbitrary holomorphic frames and
an arbitrary initial Hermitian metric. -/
theorem associated_line_degree (hdim : 0 < Module.finrank ℂ B)
    (hclosed : ClosedPowerOn ΩS (Module.finrank ℂ B - 1)) :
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
  obtain ⟨F,base,d,hd,g,L,L',H₀,his,hL,hL',hH,C,hC,N,hU,hg,hr⟩ :=
    degree_from_model Q i hs hΩ hc hn M hM hclass hinv ΩS hΩS hdim hclosed
  exact ⟨F,base,d,hd,g,L,L',H₀,his,hL,hL',hH,C,hC,N,hU,hg,
    LineQuotient.associated Q i base C hC hd g hM his N hU hg,
    fun _ => nonzero_restriction Q i hΩ hr.2.2.2.2.1,hr⟩

end NonlinearBKNMorphism.Polarized.Principal

