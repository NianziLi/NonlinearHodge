import NonlinearBKNMorphism.Geometry.Correspondence.LevelConjugate
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# Theorem 5.35 for a Hamiltonian real form and a proper immersed projection

The vertical measure is defined by pulling back the connection
extension of the relative form. Neither a closed extension nor a
choice of horizontal transport belongs to the input.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance familyDcSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance familyDcBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance familyDcBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance familyDcFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

local instance familyDcV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance familyDcMV : MeasurableSpace V := borel V
local instance familyDcMY : MeasurableSpace Y := borel Y
local instance familyDcBV : BorelSpace V := ⟨rfl⟩
local instance familyDcBY : BorelSpace Y := ⟨rfl⟩

variable (F) (hw : PreservesFiberForm g R) (hp : IsProperMap (P.f ∘ F.u))

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

set_option maxHeartbeats 900000



open AdaptedCoordinates NonlinearBKNMorphism.Linearization.Curved

variable (d : RealFormData P θ) (dom : d.InDomain m) (par : m.Parallel R)

local notation "ind₀" => connectionTwo_induces g R
local notation "ho₀" => connectionTwo_smooth g R
local notation "Z₁" => F.slice_of_induces (ind₀) (ho₀)
local notation "β₁" => levelBeta (RealFormData.smooth d) (RealFormData.domain d dom) law
  (ind₀) (ho₀) F hη hw hp
local notation "Dc₀" => levelConjugateEnergy (θ := θ) (RealFormData.smooth d) (ind₀) (ho₀) F hη
local notation "D₀" => levelEnergy (θ := θ) (RealFormData.smooth d) (ind₀) (ho₀) F hη

section
omit [MeasurableSpace S] [BorelSpace S]

include dom law hw hp par in
theorem dc_identity :
    ∃ β : S → B →L[ℝ] ℝ,
      (∀ s b, β s b = ∫ y, m.value (kField θ d.conjugate b) (F.u (F.fiberInclusion s y))
        ∂((Z₁) s).measure) ∧
      PrimitiveOf β (derivativeOne β) ∧
      ∀ s, (Dc₀) s - (D₀) s =
        -2 * (∑ i, val (derivativeOne β) s ![(b₀) s i,Complex.I • (b₀) s i]) +
        2 * ∑ i, ∫ y, kCovariant R θ d.conjugate m (F.u (F.fiberInclusion s y))
          ((b₀) s i) (Complex.I • (b₀) s i) ∂((Z₁) s).measure := by
  exact ⟨β₁,fun _ _ => rfl,
    levelBeta_primitive d.smooth (d.domain dom) law (ind₀) (ho₀) F hη hw hp,
    level_conjugate_real d.smooth (d.domain dom) law (ind₀) (ho₀) F hη hw hp par⟩

variable [PreconnectedSpace Y]
    (ha : RelativeLift (RealConnection.quotientPartial P R))
    (hd : Lifting (RealConnection.quotientDbar P R))

include dom law hw hp par he ha hd in
theorem dc_identity_kahler :
    let A := GeneratorAction.of_relative (d.relative ha hd) (d.domain dom) par he
    ∃ β : S → B →L[ℝ] ℝ,
      (∀ s b, β s b = ∫ y, m.value (kField θ d.conjugate b) (F.u (F.fiberInclusion s y))
        ∂((Z₁) s).measure) ∧
      PrimitiveOf β (derivativeOne β) ∧
      ∀ s, (Dc₀) s - (D₀) s =
        -2 * (∑ i, val (derivativeOne β) s ![(b₀) s i,Complex.I • (b₀) s i]) +
        2 * ∑ i, ∫ y, A.difference (F.u (F.fiberInclusion s y)) ((b₀) s i)
          ∂((Z₁) s).measure := by
  exact ⟨β₁,fun _ _ => rfl,
    levelBeta_primitive d.smooth (d.domain dom) law (ind₀) (ho₀) F hη hw hp,
    level_conjugate_mixed d.smooth (d.domain dom) he law (ind₀) (ho₀) F hη hw hp par
      (d.relative ha hd)⟩

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
include dom law hw hp par he ha hd hη in
theorem dc_flat_higgs [CompactSpace S]
    (hs : ClosedPowerOn η (Module.finrank ℂ B - 1))
    (hf : Linearization.RealChart.Flat (totalConnection P R θ d.conjugate d.smooth))
    (hg : PseudoFlat R θ)
    (flat : F.IsFlat (shiftedHorizontal P R θ d.conjugate d.smooth)) :
    F.IsHiggs (realHiggs P θ) :=
  level_flat_higgs F hη hp (d.parallel ha hd dom law he par hf hg hw) hs flat

end
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
