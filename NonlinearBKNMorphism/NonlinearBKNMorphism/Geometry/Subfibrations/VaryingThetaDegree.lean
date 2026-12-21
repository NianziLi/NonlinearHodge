import NonlinearBKNMorphism.Geometry.Subfibrations.ConformalDegree
import NonlinearBKNMorphism.Geometry.Subfibrations.HamiltonianSplit
import NonlinearBKNMorphism.Geometry.Correspondence.ZeroExterior

/-!
# Testing the tangential Higgs degree by conformal changes

The independence in a split metric holds in every total dimension.
An individual point with nonzero trace already produces a nonsplit
metric with nonzero degree.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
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

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {K : ∀ s, Set (FiberField P s)}
    (hs : SmoothConjugateField P θbar)
    (hk : HamiltonianInclusion g K)
    (hc : ConjugatePair K θ θbar)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local instance varyingFiberSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance varyingFiberBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance varyingFiberBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance varyingFiberFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W


include hk hc hζ in
/-- Independence in a split metric also in total dimension zero. -/
theorem split_independence
    {τ : AlmostHiggsField P} {τbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (ht : SmoothConjugateField P τbar) (hb : ConjugatePair K τ τbar) (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ G hG =
      F.exteriorDegree (realHiggs P τ) (shiftedHorizontal P R τ τbar ht)
        (verticalModel g) Ω ζ G hG := by
  rcases Nat.eq_zero_or_pos a₀ with hn | hn
  · dsimp only
    rw [F.exterior_empty hn,F.exterior_empty hn]
  · exact degree_independent_of_inclusion hs hk hc ind hΩ H hη hζ ht hb hn hl

local notation "G₀" => H.splitForm Ω η l
local notation "φ₀" => F.thetaTrace (θ₀) (A₀) (verticalModel g)

include hk hc in
theorem exists_metric_of_ne (hl : 0 < l) (hn : 1 < a₀) (t : T)
    (ht : (φ₀) (unitaryFrame (G₀) (H.hermitian_of_induces ind hΩ hη hl)) t ≠ 0) :
    ∃ (r : T → ℝ) (hr : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,ℝ) ∞ r) (hp : ∀ x, 0 < r x),
      let G := Conformal.change (G₀) r
      let hG := Conformal.hermitian (H.hermitian_of_induces ind hΩ hη hl) hr hp
      (∫ x, (φ₀) (unitaryFrame G hG) x / (a₀ : ℝ) ∂wedgeVolume G hG) ≠ 0 := by
  let h₀ := H.hermitian_of_induces ind hΩ hη hl
  let e₀ := unitaryFrame (G₀) h₀
  let A (x : T) := (F.thetaPair (θ₀) (A₀) (verticalModel g) x).compl₁₂
    ((F.π x).restrictScalars ℝ) ((F.π x).restrictScalars ℝ)
  have hA (x : T) : (A x).IsAlt := by
    intro v
    let J := F.jet (θ₀) (A₀) (verticalModel g) x
    have h := SplitCorrection.pair_skew J.K J.tangent (F.π x v) (F.π x v)
    change SplitCorrection.pair J.K J.tangent (F.π x v) (F.π x v) = 0
    linarith
  have he (e : T → Module.Basis (Fin a₀) ℂ (B × W)) :
      (φ₀) e = fun x => contraction (e x) (fun a b => A x a b) := by
    funext x
    rw [thetaTrace_eq]
    simp only [contraction,A,LinearMap.compl₁₂_apply,LinearMap.restrictScalars_apply,map_smul]
  have hφ := F.continuous_thetaTrace (e := verticalModel g) e₀
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ))
    (baseMetric _ h₀) (unitaryFrame_spec _ h₀)
  have hz : (∫ x, (φ₀) e₀ x / (a₀ : ℝ) ∂wedgeVolume (G₀) h₀) = 0 :=
    thetaDegree_of_inclusion hs hk hc ind hΩ H hη hl
  rw [he] at hφ ht hz
  obtain ⟨r,hr,hp,h⟩ := Conformal.exists_change h₀ A hA hn hφ t ht hz
  refine ⟨r,hr,hp,?_⟩
  dsimp only
  simp_rw [he]
  exact h

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
