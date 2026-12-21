import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCurvature
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalPolarization

/-!
# The polarized degree formula from a principal reduction

The relative anticanonical metric is constructed using the real reduction.
The Chern horizontal spaces are the intersections of the real tangent with
its complex rotation. Their induced lift is characterized by the extension
of the model polarization and every smooth section satisfies the degree formula.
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
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


open Graphs.Hamiltonian

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]
  [IsManifold 𝓘(ℝ,W) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
  (hs : i.split) {Ω : TwoForm E Y} (hΩ : Isometric Q i base g Ω)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])
  (n : ℕ) (w : Y → ℝ) (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w)
  (hi : ∀ k : J, ∀ y : Y, w (i.hom k • y) = w y) (hm : ModelClass Ω w n)

variable [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier] [CompactSpace S.carrier]
  (ΩS : TwoForm S.model S.carrier) (hΩS : Subfibrations.Hermitian (baseComplex S.model S.carrier) ΩS)

local instance realBase : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance realDimension : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The full conclusion, independent of the choices of principal sections,
adapted charts and auxiliary metric used to compute the tangent degree. -/
def PolarizedDegree (Ω : TwoForm E Y) (n : ℕ) : Prop :=
  ∃ (L : PrincipalConnection π) (L' : PrincipalConnection i.bundle),
    (∀ r v, L.form (i.inc r) (i.di r v) = i.dhom (L'.form r v)) ∧
    (∀ r b, L.horizontal (i.inc r) b = i.di r (L'.horizontal r b)) ∧
    (∀ r v, L.form (i.inc r) v = 0 ↔ v ∈ i.space r) ∧
    SmoothLift A B Q.f (fun x b => (associatedFamily Q L x).val b) ∧
    ∃ (C : BaseCover (dolbeaultJ F d)) (_hC : C.toCover.Smooth)
      (M : Bochner.Line.Atlas (S.model × E) X),
      M.U = (fun x => (C.atPoint x).e.source) ∧
      (∀ j k x, M.g j k x = jacobian C j k x ^ n) ∧
      SmoothTwo M.c₁ ∧ ClosedTwo M.c₁ ∧ TypeEleven (baseComplex A X) M.c₁ ∧
      Restricts Q i Ω M.c₁ ∧
      Reduction.Symplectic F.f (fun x b => (associatedFamily Q L x).val b) M.c₁ ∧
      ∀ (D : BaseCover (dolbeaultJ F d)) (hD : D.toCover.Smooth) (k : FiberwiseKahlerMetric F)
        (u : SmoothSection B E F.f),
        wedgeDegree ΩS hΩS (sectionForm u (fun x => bilinear (val M.c₁ x))) =
          (n : ℝ) * tangentDegree D hD hd k ΩS hΩS u

include hs hp hΩ hw hi hm in
/-- The anticanonical power case of Example 3.7. No auxiliary presentation
of the induced lift or comparison of two line atlases is required. -/
theorem degree_of_reduction (hdim : 0 < Module.finrank ℂ B)
    (hclosed : ClosedPowerOn ΩS (Module.finrank ℂ B - 1)) :
    PolarizedDegree Q i hd ΩS hΩS Ω n := by
  obtain ⟨_,L,L',hA,hl,hker,_⟩ := i.horizontalConnection hs
  obtain ⟨C,hC⟩ := exists_cover hd
  let f := descend Q i w
  have hf := descend_smooth Q i w hi hw
  have he := descend_eval Q i w hi
  let M := (adjustedAtlas C hC hd g f hf).tensorPower n
  refine ⟨L,L',hA,hl,hker,associated_smooth Q L,C,hC,M,rfl,fun _ _ _ => rfl,
    M.smooth_c₁,M.closed_c₁,M.type_c₁,
    restricts Q i base C hC hd g hΩ hp w f hf he n hm,
    symplectic Q i base C hC hd g hΩ hp w f hf he n hm L L' hl,?_⟩
  intro D hD k u
  exact degree_polarization C hC hd n M rfl (fun _ _ _ _ _ => rfl)
    ΩS hΩS u hdim hclosed D hD k M.c₁ M.smooth_c₁ (M.c₁_metric_exact M rfl rfl)

end NonlinearBKNMorphism.Polarized.Principal
