import NonlinearBKNMorphism.Geometry.Sections.FirstOrderComplexStructure
import NonlinearBKNMorphism.Geometry.Correspondence.BundleSection

/-!
# The graph correspondence in the original bundle coordinates

The input metrics on the two vertical bundles are the fiberwise Kähler
forms. The source of the graph also carries its own total Hermitian
metric. Each Hamiltonian system may be used for sections separately.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression
open NzLean.DifferentialGeometry.Definition216
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections SmoothMorphism

/-- The splitting reconstructed from the Dolbeault quotient in §2. -/
def dolbeaultJ (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P) : TotalJ P where
  J := Sections.inducedJ P D
  square := Sections.inducedJ_square P D
  vertical := Sections.inducedJ_vertical P D
  base := Sections.inducedJ_projects P D

/-- The complex structure used for graphs agrees with that for sections
whenever the real connection induces the given Dolbeault splitting. -/
theorem inducedJ_eq_dolbeault (H : RealConnection B V P.f)
    (D : QuotientDbar P) (h : InducesDbar P H D) :
    inducedJ P H = dolbeaultJ P D := by
  have lift (x : X) (b : B) :
      (dolbeaultJ P D).J x (H.lift x b) = H.lift x (Complex.I • b) := by
    symm
    apply (mem_antiPlane_iff P D x _ _).mp
    exact ⟨baseBar b, (h x (baseBar b)).symm⟩
  have eq : (dolbeaultJ P D).J = (inducedJ P H).J :=
    funext fun x => LinearMap.ext (inducedJ_unique P H (dolbeaultJ P D) lift x)
  suffices ∀ i j : TotalJ P, i.J = j.J → i = j from this _ _ eq.symm
  rintro ⟨i,_,_,_⟩ ⟨j,_,_,_⟩ e
  cases e
  rfl

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)
    (g₁ : FiberwiseKahlerMetric P) (g₂ : FiberwiseKahlerMetric Q)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))

def bundleMetric : GraphMetric P Q (inducedJ P H) where
  source := h
  first := fiberHermitian P g₁
  second := fiberHermitian Q g₂

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
    (hθ : SmoothConjugateField P θbar) (hη : SmoothConjugateField Q ηbar)
    (ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {σ : Measure S} {da : Measure B} [Measure.IsAddHaarMeasure da]
    {atlas : Bochner.VolumeAtlas σ da} {g : Bochner.Balanced atlas a}
    {ν : (s : S) → Measure {x // P.f x = s}}
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    {N : Type*} [LieRing N] [LieAlgebra ℂ N] [Module ℝ N]

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hθ
local notation "D₂" => shiftedHorizontal Q G η ηbar hη
local notation "m₀" => bundleMetric H g₁ g₂ h

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ B] in
/-- The Higgs test in §6.2 for the two original Dolbeault operators. -/
theorem bundle_higgs_iff (D : QuotientDbar P) (E : QuotientDbar Q)
    (hd : InducesDbar P H D) (he : InducesDbar Q G E) (f : SmoothMorphism P Q) :
    f.IsHiggs I₁ I₂ T₁ T₂ ↔
      (∀ x v, f.d x (Sections.inducedJ P D x v) =
        Sections.inducedJ Q E (f.map x) (f.d x v)) ∧
      ∀ x b, f.dv x (realVertical P x (θ.field x b)) =
        realVertical Q (f.map x) (η.field (f.map x) b) := by
  rw [inducedJ_eq_dolbeault H D hd, inducedJ_eq_dolbeault G E he]
  rfl

/-- Theorem 1.13 with the section and graph coordinates identified.
Both sides use the original smooth maps, now with the total lifts and
Higgs tensors constructed from the two real connections and fields. -/
def bundleDegreeZeroEquiv
    (p : FactorData I₁ T₁ D₁ (fiberHermitian P g₁) (Bochner.verticalModel g₁) ω₁ 0 L)
    (q : FactorData I₂ T₂ D₂ (fiberHermitian Q g₂) (Bochner.verticalModel g₂) ω₂ 0 M)
    (hn : 0 < sourceDim B V)
    (R : ∀ f : SmoothMorphism P Q, ∀ t : f.IsHiggs I₁ I₂ T₁ T₂,
      f.RegularTraces (f.fiberwise_of_pseudoholomorphic I₁ I₂ t.1) I₂ T₁ T₂ D₁ D₂ m₀ ω₁ ω₂ 0 0)
    (T : ∀ f : SmoothMorphism P Q, ∀ t : f.FiberwiseHolomorphic, f.IsFlat D₁ D₂ →
      ∃ (β : Bochner.Primitive g) (v : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (f.baseOperators I₂ T₁ T₂ D₁ D₂ m₀ t b) β), v.Harmonic) :
    {f : SmoothMorphism P Q // f.FiberwiseHolomorphic ∧ f.IsFlat D₁ D₂} ≃
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ m₀ ω₁ ω₂ μ} :=
  factorDegreeZeroEquiv (metric := m₀) μ b p q hn R T

end
end NonlinearBKNMorphism.Graphs
