import NonlinearBKNMorphism.Geometry.Correspondence.CanonicalConjugate
import NonlinearBKNMorphism.Geometry.Correspondence.ProperTransgression

/-!
# Normalized comoments on proper ambient bundles

If both projections are proper the Hamiltonian real form determines
the domain of the normalized comoment. Its existence, smoothness,
equivariance, and parallelism are automatic.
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

local instance normEnergySource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance normEnergyBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance normEnergyBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance normEnergyFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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

local instance normEnergyV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance normEnergyMV : MeasurableSpace V := borel V
local instance normEnergyMY : MeasurableSpace Y := borel Y
local instance normEnergyBV : BorelSpace V := ⟨rfl⟩
local instance normEnergyBY : BorelSpace Y := ⟨rfl⟩

variable (F) (hw : PreservesFiberForm g R) (hp : IsProperMap (P.f ∘ F.u))

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

set_option maxHeartbeats 900000



open AdaptedCoordinates NonlinearBKNMorphism.Linearization.Curved

variable [ConnectedSpace Y]
    (d : RealFormData P θ) (hkm : d.IsHamiltonian g R) (hf : IsProperMap P.f)

local notation "ind₀" => connectionTwo_induces g R
local notation "ho₀" => connectionTwo_smooth g R
local notation "Z₁" => F.slice_of_induces (ind₀) (ho₀)
local notation "Dc₀" => levelConjugateEnergy (θ := θ) (RealFormData.smooth d) (ind₀) (ho₀) F hη
local notation "D₀" => levelEnergy (θ := θ) (RealFormData.smooth d) (ind₀) (ho₀) F hη

section
omit [MeasurableSpace S] [BorelSpace S]
include hf hkm hp

include hw in
theorem normalized_dc :
    ∃! M : FiberComoment B V P.f,
      FiberNormalized P g R M ∧
      ∃ β : S → B →L[ℝ] ℝ,
        (∀ s b, β s b = ∫ y, M.value (kField θ d.conjugate b) (F.u (F.fiberInclusion s y))
          ∂((Z₁) s).measure) ∧
        PrimitiveOf β (derivativeOne β) ∧
        ∀ s, (Dc₀) s - (D₀) s =
          -2 * (∑ i, val (derivativeOne β) s ![(b₀) s i,Complex.I • (b₀) s i]) +
          2 * ∑ i, ∫ y, kCovariant R θ d.conjugate M (F.u (F.fiberInclusion s y))
            ((b₀) s i) (Complex.I • (b₀) s i) ∂((Z₁) s).measure := by
  obtain ⟨M,⟨hn,hl,ha,_⟩,_⟩ := existsUnique_proper_comoment P g R hf hw
  exact ⟨M,⟨hn,dc_identity hl F hη hw hp d ((d.inDomain_iff hn).mpr hkm) ha⟩,
    fun _ h => ProperAxes.unique hf h.1 hn⟩

theorem normalized_prime (hc : ClosedTwo Ω) :
    let M := ProperAxes.moment hf ind hΩ hc
    ∃ ζ α : Subfibrations.TwoForm B S,
      SmoothTwo ζ ∧ BaseCorrection (P := P) R M Ω ζ ∧ SmoothTwo α ∧
      (∀ (e : Module.Basis (Fin (2*k₀)) ℝ W)
        (A : FiberAtlas (P.f ∘ F.u) e (pullTwo (B × W) F.u Ω)),
        α = A.corrected (pullTwo (B × W) F.u Ω) ζ) ∧
      ∀ s, fiberPrime (g := g) (θ := θ) d.smooth hη (Z₀) s -
        fiberDouble (g := g) (θ := θ) d.smooth hη (Z₀) s =
       ∑ i, (val α s ![(b₀) s i,Complex.I • (b₀) s i] +
        ∫ y, realMoment R θ d.conjugate M (F.u (F.fiberInclusion s y)) ((b₀) s i)
          ∂((Z₀) s).measure) := by
  have hm := d.domain ((d.inDomain_iff (ProperAxes.moment_normalized hf ind hΩ hc)).mpr hkm)
  obtain ⟨hl,_,he,hd⟩ := ProperAxes.laws hf ind hΩ hc
  obtain ⟨ζ,α,hζ,hc',ha,hA,h,_⟩ := proper_prime_identity d.smooth hm he hl ind hΩ F hη hp hc hd
  exact ⟨ζ,α,hζ,hc',ha,hA,h⟩

variable (ha : RelativeLift (RealConnection.quotientPartial P R))
    (hd : Lifting (RealConnection.quotientDbar P R))

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
include hw ha hd hη in
theorem normalized_flat_higgs [CompactSpace S]
    (hs : ClosedPowerOn η (Module.finrank ℂ B - 1))
    (hflat : Linearization.RealChart.Flat (totalConnection P R θ d.conjugate d.smooth))
    (hg : PseudoFlat R θ)
    (flat : F.IsFlat (shiftedHorizontal P R θ d.conjugate d.smooth)) :
    F.IsHiggs (realHiggs P θ) := by
  obtain ⟨M,⟨_,a⟩,_⟩ := d.parallel_proper ha hd hf hkm hw hflat hg
  exact level_flat_higgs F hη hp a hs flat

end
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
